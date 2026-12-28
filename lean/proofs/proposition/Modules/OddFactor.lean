import OddCount
import Mathlib.RingTheory.PowerSeries.WellKnown
namespace OddCount
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology
noncomputable def G : PowerSeries ℤ := series.map (Nat.castRingHom ℤ)
noncomputable def full : PowerSeries ℤ := Nat.Partition.genFun fun _ j => (j : ℤ)
noncomputable def term (n : ℕ) : PowerSeries ℤ :=
  1 + ∑' j : ℕ, ((j:ℤ)+1) • (PowerSeries.X : PowerSeries ℤ)^(n*(j+1))
theorem hasFull : HasProd (fun i => term (i+1)) full := by
  simpa only [term,full,Nat.cast_add,Nat.cast_one] using!
    (Nat.Partition.hasProd_genFun (fun _ j => (j:ℤ)))
theorem hasOdd : HasProd (fun i => if Odd (i+1) then term (i+1) else 1) G := by
  let g : ℕ → ℕ → ℤ := fun i j => if Odd i then j else 0
  have eq : G = Nat.Partition.genFun g := by
    ext n
    simp [G,series,g,Finsupp.prod,apply_ite]
  rw [eq]
  convert Nat.Partition.hasProd_genFun g using 1
  funext i
  by_cases h : Odd (i+1)
  · simp only [term,g,h,ite_true,Nat.cast_add,Nat.cast_one]
    rfl
  · simp only [g,h,ite_false,PowerSeries.smul_eq_C_mul,map_zero,zero_mul,tsum_zero,add_zero]
theorem Bcoeff (k n : ℕ) : (YaqubiMirzavaziri62.B k n : ℤ) = coeff n (G^k) := by
  rw [G,← map_pow,coeff_map,coefficient]
  rfl
end OddCount
