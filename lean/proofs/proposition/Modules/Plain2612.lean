import FactorSplit
import D5.S3.Combinatorics.Partitions.DesignatedSummands
namespace OddCount
open PowerSeries
open D5.S3.Combinatorics.Partitions.DesignatedSummands
open D5.S3.Combinatorics.PowerSeries.DilatedEulerProduct
/- The plain-count lemmas below adapt TrureTuring's Apache-2.0
D5/S3/Combinatorics/Partitions/DesignatedSummands.lean at 6ee3379567ac4e527340b740fc717b75dc995b30. -/
open Finset
noncomputable def plainSeries : PowerSeries ℕ :=
  Nat.Partition.genFun (fun _ j => j)

theorem plainCount (n : ℕ) :
    Fintype.card (MarkedPartition n) = coeff n plainSeries := by
  classical
  rw [plainSeries, Nat.Partition.coeff_genFun]
  unfold MarkedPartition
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Fintype.card_pi, Fintype.card_fin, Finsupp.prod,
    Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
  exact Finset.prod_coe_sort p.parts.toFinset (fun i => p.parts.count i)

theorem plainCoeff (k n : ℕ) : markedCount k n = coeff n (plainSeries ^ k) := by
  classical
  rw [coeff_pow, markedCount]
  unfold MarkedTuple
  rw [Fintype.card_sigma]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Fintype.card_pi, plainCount]
  exact Finset.prod_coe_sort (Finset.range k) (fun i => coeff (l.1 i) plainSeries)

theorem full_eq : full = F := by
  ext n
  have h := marked_count_coeff 1 n
  rw [pow_one,plainCoeff,pow_one] at h
  rw [← h]
  simp [full,plainSeries,Finsupp.prod]
end OddCount
