/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:57:51 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningRankOne
public import CatLib.HopfAlgebra.Quantum.RankOnePair
public import CatLib.HopfAlgebra.Quantum.WeightSplitting

/-! # Clebsch–Gordan splitting at a rank-one specialization

If the largest highest weight is below the first factorial zero, the
tensor product by the fundamental module splits even before the trace
quotient. The two nonzero maps come from explicit graded highest vectors.
The statement includes the first negligible summand at WZW parameters.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.RankOne
open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type} [Field k] (D : Datum k (Fin 1))
  (n : ℕ) (hq : quantumFactorial (D.param 0) n ≠ 0) (hv : Realizable D (fun _ => n))

/-- The entire highest quotient, with the integral string grading. -/
def line : WeightModule D where
  obj := rankOneRep D (fun _ => n) 0 hq
  Index := Fin (n+1)
  p := rankOneWeightBasis D (fun _ => n) 0 hq hv.highestVector_ne_zero

instance simple : Simple (line D n hq hv) := by
  have : Simple ((WeightModule.forget D).obj (line D n hq hv)) :=
    rankOne_simple D (fun _ => n) 0 hq hv.highestVector_ne_zero
  exact (WeightModule.forget D).simple_of_simple_obj _

theorem dim : Module.finrank k (line D n hq hv).obj.V = n+1 :=
  rankOne_finrank D (fun _ => n) 0 hq hv.highestVector_ne_zero

theorem top : GradedHighest (fun _ => n) (line D n hq hv) (highestVector D (fun _ => n)) := by
  refine ⟨rankOneRep_highest D _ 0 hq, hv.highestVector_ne_zero, ?_⟩
  have h : (line D n hq hv).p.basis (0 : Fin (n+1)) = highestVector D (fun _ => n) := by
    erw [rankOneBasis_apply D (fun _ => n) 0 hq hv.highestVector_ne_zero, Fin.val_zero, dp_zero,
      map_one, Module.End.one_apply]
  rw [← h, WeightBasis.proj_basis, ite_eq_left]
  funext i
  change (n : ℤ) - ((0 : ℕ) : ℤ) * 2 = n
  simp

theorem map_of_top {Z : WeightModule D} (hZ : Z.HasIntegralWeights) {z : Z.obj.V}
    (hz : GradedHighest (fun _ => n) Z z) :
    ∃ f : line D n hq hv ⟶ Z, f ≠ 0 := by
  let u := highestLift D (fun _ => n) hz.toBoundedHighest
  let f : (line D n hq hv).obj ⟶ Z.obj := ⟨ModuleRep.linear u, ModuleRep.comm u⟩
  have hX := (top D n hq hv).hasIntegralWeights (by
    intro i
    rw [Subsingleton.elim i 0]
    exact hq)
  let g : line D n hq hv ⟶ Z := ⟨f, hX.mem hZ f⟩
  refine ⟨g, fun e => hz.ne_zero ?_⟩
  have he : g.val.hom.hom (highestVector D (fun _ => n)) = z :=
    highestLift_vector D _ hz.toBoundedHighest
  rw [← he, e]
  rfl

/-- The fundamental tensor product decomposes into the two adjacent weights. -/
theorem split [CharZero k]
    (h1 : quantumFactorial (D.param 0) 1 ≠ 0)
    (hm : quantumFactorial (D.param 0) (n+1) ≠ 0)
    (hp : quantumFactorial (D.param 0) (n+2) ≠ 0)
    (v1 : Realizable D (fun _ => 1))
    (vm : Realizable D (fun _ => n+1))
    (vp : Realizable D (fun _ => n+2)) :
    Nonempty (line D 1 h1 v1 ⊗ line D (n+1) hm vm ≅
      line D n hq hv ⊞ line D (n+2) hp vp) := by
  have hx := top D 1 h1 v1
  have hy := top D (n+1) hm vm
  have hX := hx.hasIntegralWeights (fun i => by rw [Subsingleton.elim i 0]; exact h1)
  have hY := hy.hasIntegralWeights (fun i => by rw [Subsingleton.elim i 0]; exact hm)
  have hZ := hX.tensor hY
  obtain ⟨z,hz⟩ := hx.rankOne_pair hy hm
  have hw := hx.tensor hy
  rw [show (fun _ : Fin 1 => (1 : ℕ)) + (fun _ => n+1) = fun _ => n+2 by
    funext j; simp only [Pi.add_apply]; omega] at hw
  obtain ⟨f,hf⟩ := map_of_top D n hq hv hZ hz
  obtain ⟨g,hg⟩ := map_of_top D (n+2) hp vp hZ hw
  apply WeightModule.split_pair f g hf hg
  · rw [dim, dim]; omega
  · change _ = Module.finrank k ((line D 1 h1 v1).obj.V ⊗[k] (line D (n+1) hm vm).obj.V)
    rw [Module.finrank_tensorProduct, dim, dim, dim, dim]
    omega

end CatLib.QuantumGroup.Lusztig.RankOne
