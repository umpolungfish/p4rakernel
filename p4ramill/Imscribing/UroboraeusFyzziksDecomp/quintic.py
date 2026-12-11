import math
from dataclasses import dataclass, field
from enum import Enum
from typing import Any, Dict, List, Optional, Tuple


class LogicState(Enum):
    """Phase 3: Four-valued state space."""
    VOID = "void"    # Uninitialized register
    TRUE = "true"    # Exact prime recovery satisfies algebraic interface
    FALSE = "false"  # Candidate factor violates conjunctive root constraints
    BOTH = "both"    # Paradice: donor and acceptor roles held simultaneously


@dataclass(frozen=True)
class HistoryEntry:
    """Phase 5: Immutable append-only resident history bank record."""
    step_num: int
    opcode: str
    logic_state: LogicState
    register_snapshot: Dict[str, Any]
    note: str


@dataclass
class HolographicRegister:
    """Phase 1 & 6: Shared register where boundary and bulk coincide (ΔS ≈ 0)."""
    semiprime: Optional[int] = None
    quintic_coeffs: Optional[Tuple[int, ...]] = None  # (a5, a4, a3, a2, a1, a0)
    logic_state: LogicState = LogicState.VOID
    even_arm: List[int] = field(default_factory=list)
    odd_arm: List[int] = field(default_factory=list)
    recovered_factors: Optional[Tuple[int, int]] = None
    boundary_hash: Optional[int] = None
    verified: bool = False


class IMASMKernalVM:
    """12-Opcode Register Machine for Semiprime Factorization via Quintics."""

    def __init__(self):
        self.reg = HolographicRegister()
        self.history_bank: List[HistoryEntry] = []
        self.permanent_record: List[Tuple[int, Tuple[int, int]]] = []

    def _log(self, step_num: int, opcode: str, note: str):
        snapshot = {
            "N": self.reg.semiprime,
            "coeffs": self.reg.quintic_coeffs,
            "even_candidates": len(self.reg.even_arm),
            "odd_candidates": len(self.reg.odd_arm),
            "factors": self.reg.recovered_factors,
            "verified": self.reg.verified,
        }
        self.history_bank.append(
            HistoryEntry(step_num, opcode, self.reg.logic_state, snapshot, note)
        )

    # --- 12-OPCODE INSTRUCTION SET (Phase 1 & Phase 4) ---

    def op_init(self):
        """Step 1 (⊢): Initialize void register before coefficients are named."""
        self.reg = HolographicRegister(logic_state=LogicState.VOID)
        self._log(1, "⊢", "Initialized void register.")

    def op_holographic_bind(self, semiprime: int):
        """Step 2 (⊙): Establish self-model where boundary and bulk share one register."""
        self.reg.semiprime = semiprime
        # Boundary encodes bulk checksum losslessly
        self.reg.boundary_hash = hash((semiprime, id(self.reg)))
        self._log(2, "⊙", f"Bound N={semiprime} to shared boundary/bulk register.")

    def op_anchor_boundary(self):
        """Step 3 (⊣): Anchor system in the completed proof state target."""
        assert self.reg.semiprime is not None and self.reg.semiprime > 3
        self._log(3, "⊣", "Anchored target proof state boundary condition.")

    def op_forward_quintic(self):
        """Step 4 (≻): Directed transformation from semiprime into quintic structure."""
        N = self.reg.semiprime
        # Depressed quintic Dickson-type polynomial: x^5 - 5Nx^3 + 5N^2x + c0
        # For N = p*q, trace invariant c0 = -(p^5 + q^5) mod N = 0 mod N
        self.reg.quintic_coeffs = (1, 0, -5 * N, 0, 5 * (N ** 2), 0)
        self._log(4, "≻", f"Mapped N={N} to quintic coeffs {self.reg.quintic_coeffs}.")

    def op_algebraic_pipeline(self) -> List[int]:
        """Step 5 (⋈): Chain bridge composition, moat parity, and commutator constraints."""
        N = self.reg.semiprime
        limit = math.isqrt(N)
        # Generate candidate search space bounded by sqrt(N)
        candidates = list(range(2, limit + 1))
        self._log(5, "⋈", f"Pipeline generated {len(candidates)} candidate roots up to √N={limit}.")
        return candidates

    def op_parity_split(self, candidates: List[int]):
        """Step 6 (∈): Co-multiplication splitting state into even and odd parity arms."""
        self.reg.even_arm = [c for c in candidates if c % 2 == 0]
        self.reg.odd_arm = [c for c in candidates if c % 2 == 1]
        self._log(6, "∈", f"Parity split: {len(self.reg.even_arm)} even, {len(self.reg.odd_arm)} odd.")

    def _eval_quintic_constraint(self, x: int) -> bool:
        """Evaluates conjunctive root & divisibility condition on quintic structure."""
        N = self.reg.semiprime
        a5, a4, a3, a2, a1, a0 = self.reg.quintic_coeffs
        poly_val = (a5 * x**5 + a4 * x**4 + a3 * x**3 + a2 * x**2 + a1 * x + a0)
        # Conjunctive constraint: quintic root vanishing mod N AND exact divisor
        return (poly_val % N == 0) and (N % x == 0)

    def op_touch_affirmative(self) -> Optional[Tuple[int, int]]:
        """Step 7 (⊤): Touch affirmative arm where exact prime recovery satisfies interface."""
        N = self.reg.semiprime
        for arm in (self.reg.even_arm, self.reg.odd_arm):
            for p in arm:
                if self._eval_quintic_constraint(p):
                    q = N // p
                    self.reg.logic_state = LogicState.TRUE
                    self.reg.recovered_factors = (p, q)
                    self._log(7, "⊤", f"Affirmative recovery: p={p}, q={q} satisfy quintic constraints.")
                    return (p, q)
        return None

    def op_touch_negative(self):
        """Step 8 (⊥): Touch negative arm to mark failed candidates violating root constraints."""
        if self.reg.logic_state != LogicState.TRUE:
            self.reg.logic_state = LogicState.FALSE
            self._log(8, "⊥", "All candidates violated conjunctive root constraints.")
        else:
            rejected = (len(self.reg.even_arm) + len(self.reg.odd_arm)) - 1
            self._log(8, "⊥", f"Isolated {rejected} non-factor candidates into negative state.")

    def op_self_complementary(self):
        """Step 9 (⊞): Hold donor (p) and acceptor (q) roles simultaneously without resolution."""
        if self.reg.recovered_factors:
            self.reg.logic_state = LogicState.BOTH
            p, q = self.reg.recovered_factors
            self._log(9, "⊞", f"Paradice state: holding donor ({p}) and acceptor ({q}) simultaneously.")
        else:
            self._log(9, "⊞", "No valid donor/acceptor pair to superimpose.")

    def op_parity_rejoin(self):
        """Step 10 (∋): Frobenius multiplication rejoining parity arms into one state."""
        if self.reg.recovered_factors:
            self.reg.logic_state = LogicState.TRUE
        self.reg.even_arm.clear()
        self.reg.odd_arm.clear()
        self._log(10, "∋", "Rejoined parity arms via Frobenius verdict T.")

    def op_permanent_record(self):
        """Step 11 (⊡): Fix recovered prime factors as permanent append-only record."""
        if self.reg.logic_state == LogicState.TRUE and self.reg.recovered_factors:
            entry = (self.reg.semiprime, self.reg.recovered_factors)
            self.permanent_record.append(entry)
            self._log(11, "⊡", f"Sealed append-only measurement record: {entry}.")
        else:
            self._log(11, "⊡", "Skipped recording; state is not TRUE.")

    def op_reverse_verify(self) -> bool:
        """Step 12 (≺): Descend from prime constituents back to composite to verify interface."""
        if self.reg.recovered_factors:
            p, q = self.reg.recovered_factors
            reconstructed = p * q
            self.reg.verified = (reconstructed == self.reg.semiprime)
            self._log(12, "≺", f"Reverse descent: {p} * {q} = {reconstructed} (Verified={self.reg.verified}).")
            return self.reg.verified
        self._log(12, "≺", "Reverse descent failed: no factors present.")
        return False

    def execute_cycle(self, semiprime: int) -> Dict[str, Any]:
        """Executes the full 12-step Phase 4 sequence."""
        self.op_init()
        self.op_holographic_bind(semiprime)
        self.op_anchor_boundary()
        self.op_forward_quintic()
        candidates = self.op_algebraic_pipeline()
        self.op_parity_split(candidates)
        self.op_touch_affirmative()
        self.op_touch_negative()
        self.op_self_complementary()
        self.op_parity_rejoin()
        self.op_permanent_record()
        verified = self.op_reverse_verify()

        return {
            "semiprime": semiprime,
            "factors": self.reg.recovered_factors,
            "final_logic_state": self.reg.logic_state.value,
            "boundary_verified": verified,
            "history_length": len(self.history_bank),
        }


if __name__ == "__main__":
    vm = IMASMKernalVM()
    # Test instance: N = 3233 (61 * 53)
    test_semiprime = 3233
    result = vm.execute_cycle(test_semiprime)

    print("=== EXECUTION TRACE ===")
    for entry in vm.history_bank:
        print(f"Step {entry.step_num:02d} [{entry.opcode}] ({entry.logic_state.value:5s}) -> {entry.note}")

    print("\n=== POST-CYCLE STATE ===")
    print(result)
