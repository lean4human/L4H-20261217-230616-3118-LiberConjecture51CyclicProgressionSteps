-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S0.Certificates.Combinatorics.LiberCyclicProgressionRefutation

-- Benjamin Liber, arXiv:2509.07926v2, §5, Conjecture 5.1, p. 12.
-- The refutation is Trureturing's pinned result.
open D5.S0.Certificates.Combinatorics.LiberCyclicProgressionRefutation

private theorem liber51UpstreamLeastStepBound {N L d : Nat} {A : Set (Fin N)}
    (hL : 3 ≤ L) (h : IsLeastStep L A d) : 2 * d < N := by
  obtain ⟨⟨_, base, hinj, hA⟩, hmin⟩ := h
  let first : Fin L := ⟨0, by omega⟩
  let second : Fin L := ⟨1, by omega⟩
  let third : Fin L := ⟨2, by omega⟩
  -- Reducing the step modulo N preserves the listing. A zero residue repeats.
  have hmod : position (l := L) base (d % N) = position base d := by
    funext i
    apply Fin.ext
    change (base.val + i.val * (d % N)) % N = (base.val + i.val * d) % N
    calc
      _ = (base.val + (i.val * (d % N)) % N) % N := (Nat.add_mod_mod _ _ _).symm
      _ = _ := by rw [Nat.mul_mod_mod, Nat.add_mod_mod]
  have hresidue : 0 < d % N := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hcollision : position base d first = position base d second := by
      rw [← hmod, hzero] <;> rfl
    have : (0 : Nat) = 1 := congrArg Fin.val (hinj hcollision)
    omega
  have hnormalized : Represents L A (d % N) := by
    refine ⟨hresidue, base, ?_⟩
    rw [hmod]
    exact ⟨hinj, hA⟩
  have hdN : d < N :=
    Nat.lt_of_le_of_lt (hmin _ hnormalized) (Nat.mod_lt _ (Nat.zero_lt_of_lt base.isLt))
  -- Liber credits Kenneth Berglund for reversing the listing with step N - d.
  let lastIndex : Fin L := ⟨L - 1, by omega⟩
  have hreverse (i : Fin L) :
      position (position base d lastIndex) (N - d) i = position base d i.rev := by
    apply Fin.ext
    change ((base.val + (L - 1) * d) % N + i.val * (N - d)) % N =
      (base.val + i.rev.val * d) % N
    have hindex : i.rev.val + i.val = L - 1 := by
      have hi := i.isLt
      rw [Fin.val_rev]
      omega
    have hsum : (L - 1) * d + i.val * (N - d) = i.rev.val * d + i.val * N := by
      rw [← hindex, Nat.add_mul, Nat.add_assoc, ← Nat.mul_add,
        Nat.add_sub_of_le (Nat.le_of_lt hdN)]
    rw [Nat.mod_add_mod, Nat.add_assoc, hsum, ← Nat.add_assoc, Nat.add_mul_mod_self_right]
  have hreversed : Represents L A (N - d) := by
    refine ⟨by omega, position base d lastIndex, ?_, ?_⟩
    · intro i j hij
      rw [hreverse i, hreverse j] at hij
      exact Fin.rev_inj.mp (hinj hij)
    · rw [hA]
      apply Set.ext
      intro x
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨i.rev, ?_⟩
        rw [hreverse, Fin.rev_rev]
        exact hi
      · rintro ⟨i, hi⟩
        exact ⟨i.rev, (hreverse i).symm.trans hi⟩
  have hminimal := hmin _ hreversed
  -- A step of exactly half the modulus repeats at indices zero and two.
  have hne : 2 * d ≠ N := by
    intro heq
    have hcollision : position base d first = position base d third := by
      apply Fin.ext
      change (base.val + 0 * d) % N = (base.val + 2 * d) % N
      rw [Nat.zero_mul, Nat.add_zero, heq, Nat.add_mod_right]
    have : (0 : Nat) = 2 := congrArg Fin.val (hinj hcollision)
    omega
  omega

private theorem liber51LeastStep_iff {N L d : Nat} {A : Set (Fin N)} (hL : 3 ≤ L) :
    liber51LeastStep L A d ↔ IsLeastStep L A d := by
  constructor
  · rintro ⟨⟨hpos, hbound, hbase⟩, hmin⟩
    refine ⟨⟨hpos, hbase⟩, ?_⟩
    intro e he
    by_cases hde : d ≤ e
    · exact hde
    · exact hmin e ⟨he.1, by omega, he.2⟩
  · intro h
    refine ⟨⟨h.1.1, liber51UpstreamLeastStepBound hL h, h.1.2⟩, ?_⟩
    intro e he
    exact h.2 e ⟨he.1, he.2.2⟩

private theorem liber51Gcds_eq (N L : Nat) (hL : 3 ≤ L) : liber51Gcds N L = gcds N L := by
  apply Set.ext
  intro g
  simp only [liber51Gcds, gcds, Set.mem_ofPred_eq, liber51LeastStep_iff hL]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S0.Certificates.Combinatorics.LiberCyclicProgressionRefutation.result
  intro m n k hm hn hk hnm hL
  rw [← liber51Gcds_eq _ _ hL]
  exact h m n k hm hn hk hnm hL
