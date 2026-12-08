import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.SetTheory.Cardinal.Finite

/- The marked partition and tuple types adapt TrureTuring's Apache-2.0
   DesignatedSummands.lean at 83f09341cbb0bcc9a12ebf34cc5329ef751faf20
   by restricting every component to odd parts. -/

/-- A partition of `m` into odd parts, with one occurrence designated per part size. -/
def YaqubiMirzavaziri62.OddMarkedPartition (m : ℕ) :=
  Σ p : {p : m.Partition // ∀ d ∈ p.parts, Odd d},
    (d : p.1.parts.toFinset) → Fin (p.1.parts.count d.1)

/-- An ordered tuple of `k` odd marked partitions of total size `m`. -/
def YaqubiMirzavaziri62.OddMarkedTuple (k m : ℕ) :=
  Σ sizes : (Finset.range k).finsuppAntidiag m,
    (i : Finset.range k) → YaqubiMirzavaziri62.OddMarkedPartition (sizes.1 i.1)

/-- The count `B_k(m)` in Definition 2.1. -/
noncomputable def YaqubiMirzavaziri62.B (k m : ℕ) : ℕ :=
  Nat.card (YaqubiMirzavaziri62.OddMarkedTuple k m)

/-- Yaqubi–Mirzavaziri, arXiv:2611.05623v2, Conjecture 6.2. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 0 < k → ∀ e : ℕ,
    (∀ n : ℕ, 2 ^ e ∣ YaqubiMirzavaziri62.B k (4 * n + 3)) ↔
      e ≤ (if k % 8 = 1 then 2
           else if k % 8 = 6 then 3
           else padicValNat 2 (YaqubiMirzavaziri62.B k 3))
