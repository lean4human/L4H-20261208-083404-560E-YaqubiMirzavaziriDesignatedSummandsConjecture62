import Target
import Mathlib.RingTheory.PowerSeries.Expand
/- Adapted from the Apache-2.0 TrureTuring file
D5/S3/Combinatorics/Partitions/DesignatedSummands.lean at f00d80e8d2fa515f44fb8d679e0f9c501deeccfe.
Weights at even part sizes are zero. -/
namespace OddCount
open YaqubiMirzavaziri62 Finset PowerSeries
noncomputable instance oddFinite (n : ℕ) : Fintype (OddMarkedPartition n) := by
  classical
  unfold OddMarkedPartition
  infer_instance
noncomputable instance tupleFinite (k n : ℕ) : Fintype (OddMarkedTuple k n) := by
  classical
  unfold OddMarkedTuple
  infer_instance
noncomputable def series : PowerSeries ℕ :=
  Nat.Partition.genFun fun i j => if Odd i then j else 0
theorem count (n : ℕ) : Fintype.card (OddMarkedPartition n) = coeff n series := by
  classical
  rw [series,Nat.Partition.coeff_genFun]
  unfold OddMarkedPartition
  rw [Fintype.card_sigma]
  let ok := fun p : n.Partition => ∀ d ∈ p.parts, Odd d
  let val := fun p : n.Partition => ∏ i ∈ p.parts.toFinset, p.parts.count i
  calc
    _ = ∑ p : {p : n.Partition // ok p}, val p.val := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [Fintype.card_pi,Fintype.card_fin]
      exact Finset.prod_coe_sort p.val.parts.toFinset (fun i => p.val.parts.count i)
    _ = ∑ p : n.Partition, if ok p then val p else 0 := by
      rw [← Finset.sum_filter]
      symm
      exact Finset.sum_subtype _ (by intro p; simp) val
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [Finsupp.prod,Multiset.toFinsupp_support,Multiset.toFinsupp_apply]
      by_cases h : ok p
      · rw [ite_eq_left h]
        exact Finset.prod_congr rfl (fun d hd => (ite_eq_left (h d (Multiset.mem_toFinset.mp hd))).symm)
      rw [ite_eq_right h]
      unfold ok at h
      push Not at h
      obtain ⟨d,hd,bad⟩ := h
      exact (Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hd) (ite_eq_right bad)).symm
theorem coefficient (k n : ℕ) : B k n = coeff n (series^k) := by
  classical
  rw [B,Nat.card_eq_fintype_card,coeff_pow]
  unfold OddMarkedTuple
  rw [Fintype.card_sigma]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Fintype.card_pi,count]
  exact Finset.prod_coe_sort (Finset.range k) (fun i => coeff (l.1 i) series)
end OddCount
