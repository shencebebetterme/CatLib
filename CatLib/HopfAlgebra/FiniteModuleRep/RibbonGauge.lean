/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:39:35 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.RibbonRestriction
public import CatLib.HopfAlgebra.FiniteModuleRep.TwistMonoidal
public import CatLib.HopfAlgebra.ModuleRep.TwistBraided

/-! # Ribbon equivalences with a nontrivial tensor comparison

An automorphism of a commutative Hopf algebra can carry the universal
R-matrix to a twist of itself. Its restriction functor is then braided
with the corresponding tensorator. This need not yield a monoidal
identification of the two fiber functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open CategoryTheory MonoidalCategory Functor.LaxMonoidal FiniteModuleRep TensorLeg
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k]
local notation "C" => FiniteModuleRep k H

section
variable [Ring H] [HopfAlgebra k H] (q : QuasitriangularStructure k H)

/-- An equivalence of ribbon categories without a marking by the fiber functor. -/
def RibbonEquivalent (r s : q.RepRibbon) : Prop :=
  letI := braidedCategory q
  letI := rigidCategory q.antipode_bijective
  ∃ E : C ≌ C, E.functor.Linear k ∧ ∃ b : E.functor.Braided, letI := b
    ∀ X, E.functor.map (r.θ.hom.app X) = s.θ.hom.app (E.functor.obj X)

theorem RibbonFiberEquivalent.ribbonEquivalent {r s : q.RepRibbon}
    (h : q.RibbonFiberEquivalent r s) : q.RibbonEquivalent r s := by
  obtain ⟨E, l, b, _, t⟩ := h
  exact ⟨E, l, b, t⟩

end

variable [CommRing H] [HopfAlgebra k H] (q : QuasitriangularStructure k H)
  (e : H ≃ₐc[k] H) (J : (H ⊗[k] H)ˣ) (hJ : IsBialgebraTwist k J)
local notation "F" => restrict k e.toAlgEquiv.toAlgHom

/-- The action of J intertwines the representations because the tensor-square
algebra is commutative. -/
def gaugeTensorIso (X Y : C) :
    (F).obj X ⊗ (F).obj Y ≅ (F).obj (X ⊗ Y) := by
  apply isoMk (QuasiBialgebra.tensorActionEquiv J X Y).toModuleIso
  intro a t
  change X.tensorAction Y J.val ((tensor ((F).obj X) ((F).obj Y)).ρ a t) =
    (tensor X Y).ρ (e a) (X.tensorAction Y J.val t)
  have he := restrict_tensor_ρ k e.toBialgHom X Y a
  change (tensor ((F).obj X) ((F).obj Y)).ρ a = (tensor X Y).ρ (e a) at he
  rw [he]
  exact LinearMap.congr_fun
    ((Commute.all J.val (Coalgebra.comul (e a))).map (X.tensorAction Y)).eq t

/-- Naturality and coherence follow by forgetting to modules over the field. -/
@[instance_reducible] def gaugeMonoidal : (F).Monoidal := by
  letI := twistMonoidal k H J hJ
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := restrictUnitIso k e.toBialgHom
    μIso := gaugeTensorIso e J
    μIso_hom_natural_left := fun u X => hom_ext (μ_natural_left (forget k H) u X)
    μIso_hom_natural_right := fun X u => hom_ext (μ_natural_right (forget k H) X u)
    associativity := fun X Y Z =>
      hom_ext (Functor.LaxMonoidal.associativity (forget k H) X Y Z)
    left_unitality := fun X => hom_ext (left_unitality (forget k H) X)
    right_unitality := fun X => hom_ext (right_unitality (forget k H) X) }

/-- The gauge equation is exactly what makes this equivalence braided. -/
@[instance_reducible] def gaugeBraided
    (he : TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap q.R.val =
      (twistR J q.R).val) :
    letI := braidedCategory q
    (F).Braided := by
  letI := braidedCategory q
  refine { toMonoidal := gaugeMonoidal e J hJ, braided := ?_ }
  intro X Y
  apply hom_ext
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun z => ?_
  change TensorProduct.comm k X.V Y.V (X.tensorAction Y q.R.val (X.tensorAction Y J.val z)) =
    Y.tensorAction X J.val (TensorProduct.comm k X.V Y.V
      ((((F).obj X).tensorAction ((F).obj Y) q.R.val) z))
  have h := tensorAction_restrict e q.R.val X Y
  dsimp only at h
  rw [he] at h
  rw [h]
  exact ModuleRep.twist_cross q (J := J) X.asModuleRep Y.asModuleRep z

include hJ in
theorem ribbonEquivalent_of_gauge {r s : q.RibbonElement}
    (he : TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap q.R.val =
      (twistR J q.R).val) (hv : e s.v.val = r.v.val) :
    q.RibbonEquivalent r.toRibbonStructure s.toRibbonStructure := by
  let := braidedCategory q
  let := rigidCategory q.antipode_bijective
  refine ⟨restrictEquivalence k e.toAlgEquiv,
    inferInstanceAs ((F).Linear k), gaugeBraided q e J hJ he, ?_⟩
  have hi : e s.v.inv = r.v.inv := by
    exact left_inv_eq_right_inv (a := r.v.val)
      (by rw [← hv, ← map_mul, s.v.inv_val, map_one]) r.v.val_inv
  intro X
  apply hom_ext
  apply ModuleCat.hom_ext
  exact congrArg X.ρ hi.symm

end CatLib.QuasitriangularStructure
