import OddFactor
namespace OddCount
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology
theorem pairs (n : ℕ) :
    (∏ i ∈ range (2*n), term (i+1)) =
    (∏ i ∈ range (2*n), if Odd (i+1) then term (i+1) else 1) *
      ∏ i ∈ range n, term (2*(i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a : Odd (2*n+1) := ⟨n,rfl⟩
    have b : ¬Odd (2*n+1+1) := by rintro ⟨j,h⟩; omega
    rw [Nat.mul_succ,prod_range_succ,prod_range_succ,ih]
    simp only [prod_range_succ,a,b,ite_true,ite_false,mul_one,Nat.mul_succ]
    ring
theorem split (cont : Continuous (expand 2 (by decide) (R:=ℤ))) :
    full = G * expand 2 (by decide) full := by
  have shift : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have h := hasFull.tendsto_prod_nat.comp shift
  have g := hasOdd.tendsto_prod_nat.comp shift
  have e (n : ℕ) (hn : n ≠ 0) : expand 2 (by decide) (term n) = term (2*n) := by
    have hs := Nat.Partition.summable_genFun_term' (fun _ j => (j:ℤ)) hn
    unfold term
    rw [map_add,map_one]
    simp only [Nat.cast_add,Nat.cast_one] at hs
    congr 1
    refine (hs.map_tsum (expand 2 (by decide) (R:=ℤ)).toAddMonoidHom cont).trans ?_
    apply tsum_congr
    intro j
    change expand 2 (by decide) (((j:ℤ)+1) • (PowerSeries.X : PowerSeries ℤ)^(n*(j+1))) = ((j:ℤ)+1) • (PowerSeries.X : PowerSeries ℤ)^(2*n*(j+1))
    simp only [zsmul_eq_mul,map_mul,map_intCast,map_pow,expand_X,← pow_mul,mul_assoc]
  have c := (cont.tendsto full).comp hasFull.tendsto_prod_nat
  simp only [Function.comp_def,map_prod,e _ (Nat.succ_ne_zero _)] at c
  exact tendsto_nhds_unique (h.congr pairs) (g.mul c)
end OddCount
