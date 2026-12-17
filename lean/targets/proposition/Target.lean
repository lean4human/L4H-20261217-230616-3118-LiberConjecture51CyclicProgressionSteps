import Mathlib.Data.Set.Defs

def liber51Position {N L : Nat} (base : Fin N) (d : Nat) (i : Fin L) : Fin N :=
  ⟨(base.val + i.val * d) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt base.isLt)⟩

/-- The step lies strictly between zero and half the modulus and lists exactly A. -/
def liber51ValidStep {N : Nat} (L : Nat) (A : Set (Fin N)) (d : Nat) : Prop :=
  0 < d ∧ 2 * d < N ∧ ∃ base : Fin N,
    Function.Injective (liber51Position (L := L) base d) ∧
      A = {x | ∃ i : Fin L, liber51Position base d i = x}

/-- The minimum compares all valid steps for A, with a fresh choice of base. -/
def liber51LeastStep {N : Nat} (L : Nat) (A : Set (Fin N)) (d : Nat) : Prop :=
  liber51ValidStep L A d ∧ ∀ e : Nat, liber51ValidStep L A e → d ≤ e

def liber51Gcds (N L : Nat) : Set Nat :=
  {g | ∃ (A : Set (Fin N)) (d : Nat), liber51LeastStep L A d ∧ Nat.gcd d L = g}

/-- Benjamin Liber, arXiv:2509.07926v2, Conjecture 5.1, p. 12. -/
def wishpool_target_prop : Prop :=
  ∀ m n k : Nat, 0 < m → 0 < n → 0 < k → n < m → 3 ≤ n * k →
    liber51Gcds (m * k) (n * k) = {g | 1 ≤ g ∧ g ≤ m ∧ g ∣ n * k}
