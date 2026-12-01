/* Native SIXTEEN_3 Conway evolution as a retained organism task. */
#pragma once
#include "kernel/inclosure.h"
#include <algorithm>
#include <array>
#include <cstdint>
#include <sstream>

namespace lean {

/**
 * A finite rectangular SIXTEEN_3 cellular automaton.
 *
 * Each of the four membership rails N,T,F,B evolves independently by B3/S23.
 * The grid update is synchronous: every next-generation cell is computed from
 * the same previous-generation board. The task feeds one selected cell to the
 * enclosing organism while retaining the complete board in its learner
 * context and JSON snapshot.
 *
 * Configuration:
 *   SIXTEEN3-LIFE/1
 *   generations=<natural>
 *   boundary=dead|toroidal
 *   <rows of hexadecimal masks, '.' for 0 and '#' for mask 2>
 */
class organism_life_task final : public organism_task {
    static constexpr unsigned context_magic = 0x53334c31u; // "S3L1"
    size_t m_width = 0;
    size_t m_height = 0;
    size_t m_generation_limit = 0;
    size_t m_generation = 0;
    bool m_toroidal = false;
    std::vector<sixteen3> m_initial;
    std::vector<sixteen3> m_previous;
    std::vector<sixteen3> m_cells;
    std::array<size_t, 4> m_births{{0, 0, 0, 0}};
    std::array<size_t, 4> m_deaths{{0, 0, 0, 0}};
    std::array<size_t, 4> m_survivals{{0, 0, 0, 0}};

    static void strip_cr(std::string & line) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
    }

    static size_t parse_count(std::string const & text, char const * field) {
        if (text.empty() || !std::all_of(text.begin(), text.end(), [](char c) {
                return c >= '0' && c <= '9';
            }))
            throw std::invalid_argument(std::string("invalid LIFE ") + field);
        size_t used = 0;
        unsigned long long value = 0;
        try { value = std::stoull(text, &used); }
        catch (...) { throw std::invalid_argument(std::string("invalid LIFE ") + field); }
        if (used != text.size() || value > static_cast<unsigned long long>(SIZE_MAX))
            throw std::invalid_argument(std::string("invalid LIFE ") + field);
        return static_cast<size_t>(value);
    }

    static unsigned parse_cell(char c) {
        if (c == '.') return 0;
        if (c == '#') return 2;
        if (c >= '0' && c <= '9') return static_cast<unsigned>(c - '0');
        if (c >= 'a' && c <= 'f') return 10u + static_cast<unsigned>(c - 'a');
        if (c >= 'A' && c <= 'F') return 10u + static_cast<unsigned>(c - 'A');
        throw std::invalid_argument("LIFE cells must be hexadecimal masks 0..f, '.' or '#'");
    }

    void parse(std::string const & configuration) {
        std::istringstream input(configuration);
        std::string line;
        if (!std::getline(input, line)) throw std::invalid_argument("missing SIXTEEN3-LIFE header");
        strip_cr(line);
        if (line != "SIXTEEN3-LIFE/1")
            throw std::invalid_argument("expected SIXTEEN3-LIFE/1 configuration header");

        if (!std::getline(input, line)) throw std::invalid_argument("missing LIFE generations");
        strip_cr(line);
        static std::string const generation_prefix = "generations=";
        if (line.compare(0, generation_prefix.size(), generation_prefix) != 0)
            throw std::invalid_argument("expected generations=<natural>");
        m_generation_limit = parse_count(line.substr(generation_prefix.size()), "generation limit");

        if (!std::getline(input, line)) throw std::invalid_argument("missing LIFE boundary");
        strip_cr(line);
        if (line == "boundary=dead") m_toroidal = false;
        else if (line == "boundary=toroidal") m_toroidal = true;
        else throw std::invalid_argument("LIFE boundary must be dead or toroidal");

        while (std::getline(input, line)) {
            strip_cr(line);
            if (line.empty()) continue;
            if (m_width == 0) m_width = line.size();
            if (line.size() != m_width)
                throw std::invalid_argument("LIFE pattern must be rectangular");
            if (m_width > 4096 || m_height >= 4096 || m_width * (m_height + 1) > 16384)
                throw std::invalid_argument("LIFE grid exceeds 16384 cells");
            for (char c : line) m_cells.push_back(sixteen3::from_mask(parse_cell(c)));
            ++m_height;
        }
        if (m_width == 0 || m_height == 0)
            throw std::invalid_argument("LIFE pattern must contain at least one nonempty row");
        if (m_toroidal && (m_width < 3 || m_height < 3))
            throw std::invalid_argument("toroidal LIFE grids must be at least 3 by 3");
        m_initial = m_cells;
        m_previous = m_cells;
    }

    std::vector<unsigned> context_tokens() const {
        // VGI context queries only accept numeral nibbles, so every scalar
        // (magic, dimensions, generation, boundary, per-rail event counts)
        // is emitted as a fixed 32-bit nibble stream; cell masks are
        // already nibbles.
        std::vector<unsigned> result;
        auto push = [&result](unsigned value) {
            for (int shift = 28; shift >= 0; shift -= 4)
                result.push_back((value >> shift) & 0xFu);
        };
        push(context_magic);
        push(static_cast<unsigned>(m_width));
        push(static_cast<unsigned>(m_height));
        push(static_cast<unsigned>(m_generation));
        push(m_toroidal ? 1u : 0u);
        for (auto value : m_births) push(static_cast<unsigned>(value));
        for (auto value : m_deaths) push(static_cast<unsigned>(value));
        for (auto value : m_survivals) push(static_cast<unsigned>(value));
        for (auto value : m_cells) result.push_back(value.mask());
        return result;
    }

    static void write_cells(std::ostringstream & out, std::vector<sixteen3> const & cells) {
        out << "[";
        for (size_t i = 0; i < cells.size(); ++i) {
            if (i) out << ",";
            out << cells[i].mask();
        }
        out << "]";
    }

public:
    explicit organism_life_task(std::string const & configuration) {
        parse(configuration);
    }

    size_t components() const override { return m_cells.size(); }
    bool closed() const override { return m_generation >= m_generation_limit; }
    bool should_yield() const override { return false; }
    bool once_per_growth() const override { return true; }

    std::vector<unsigned> source_tokens() const override {
        // The VGI source context only accepts numeral nibbles, so the magic,
        // dimensions and boundary flag are emitted as fixed 32-bit nibble
        // streams; the initial board cells are already nibbles.
        std::vector<unsigned> result;
        auto push = [&result](unsigned value) {
            for (int shift = 28; shift >= 0; shift -= 4)
                result.push_back((value >> shift) & 0xFu);
        };
        push(context_magic);
        push(static_cast<unsigned>(m_width));
        push(static_cast<unsigned>(m_height));
        push(m_toroidal ? 1u : 0u);
        for (auto value : m_initial) result.push_back(value.mask());
        return result;
    }

    organism_task_observation advance(size_t component) override {
        if (component >= m_cells.size()) throw std::out_of_range("SIXTEEN_3 LIFE cell");
        if (closed())
            return {component, sixteen3_none(), true, snapshot(), context_tokens(), false};

        std::vector<sixteen3> next(m_cells.size(), sixteen3_none());
        m_births.fill(0);
        m_deaths.fill(0);
        m_survivals.fill(0);

        for (size_t y = 0; y < m_height; ++y) {
            for (size_t x = 0; x < m_width; ++x) {
                size_t index = y * m_width + x;
                unsigned neighbors[4] = {0, 0, 0, 0};
                for (int dy = -1; dy <= 1; ++dy) {
                    for (int dx = -1; dx <= 1; ++dx) {
                        if (dx == 0 && dy == 0) continue;
                        int nx = static_cast<int>(x) + dx;
                        int ny = static_cast<int>(y) + dy;
                        if (m_toroidal) {
                            nx = (nx + static_cast<int>(m_width)) % static_cast<int>(m_width);
                            ny = (ny + static_cast<int>(m_height)) % static_cast<int>(m_height);
                        } else if (nx < 0 || ny < 0 ||
                                   nx >= static_cast<int>(m_width) ||
                                   ny >= static_cast<int>(m_height)) {
                            continue;
                        }
                        unsigned mask = m_cells[static_cast<size_t>(ny) * m_width +
                                                static_cast<size_t>(nx)].mask();
                        for (unsigned rail = 0; rail < 4; ++rail)
                            if (mask & (1u << rail)) ++neighbors[rail];
                    }
                }

                unsigned before = m_cells[index].mask();
                unsigned after = 0;
                for (unsigned rail = 0; rail < 4; ++rail) {
                    bool alive = (before & (1u << rail)) != 0;
                    bool next_alive = neighbors[rail] == 3 || (alive && neighbors[rail] == 2);
                    if (next_alive) after |= 1u << rail;
                    if (next_alive && !alive) ++m_births[rail];
                    else if (!next_alive && alive) ++m_deaths[rail];
                    else if (next_alive && alive) ++m_survivals[rail];
                }
                next[index] = sixteen3::from_mask(after);
            }
        }

        m_previous = m_cells;
        m_cells.swap(next);
        ++m_generation;
        return {component, m_cells[component], closed(), snapshot(), context_tokens(), true};
    }

    std::string snapshot() const override {
        std::ostringstream out;
        out << "{\"schema\":\"sixteen3-life-v1\",\"width\":" << m_width
            << ",\"height\":" << m_height
            << ",\"boundary\":\"" << (m_toroidal ? "toroidal" : "dead") << "\""
            << ",\"generation\":" << m_generation
            << ",\"generation_limit\":" << m_generation_limit
            << ",\"initial_cells\":";
        write_cells(out, m_initial);
        out << ",\"previous_cells\":";
        write_cells(out, m_previous);
        out << ",\"cells\":";
        write_cells(out, m_cells);
        out << ",\"births\":[";
        for (size_t i = 0; i < 4; ++i) { if (i) out << ","; out << m_births[i]; }
        out << "],\"deaths\":[";
        for (size_t i = 0; i < 4; ++i) { if (i) out << ","; out << m_deaths[i]; }
        out << "],\"survivals\":[";
        for (size_t i = 0; i < 4; ++i) { if (i) out << ","; out << m_survivals[i]; }
        out << "]}";
        return out.str();
    }

    size_t generation() const { return m_generation; }
    size_t generation_limit() const { return m_generation_limit; }
    std::vector<sixteen3> const & cells() const { return m_cells; }
};

} // namespace lean
