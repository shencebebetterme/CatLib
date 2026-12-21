/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:11:14 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Marked.Extension

/-! # Realizing and reading the metric group of a marked extension -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraidedFusion
open CategoryTheory MonoidalCategory PointedBraiding AbelianThreeCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k : Type u} [Field k] {C D E : PointedBraidedFusion k}
attribute [local instance] asBraided
attribute [local instance] Abelian.hasFiniteBiproducts
variable [IsAlgClosed k]
variable [CharZero k] {B : Type u} [CommGroup B] [Finite B]

namespace Base
variable {S : Base k B}

/-- The self-crossing form and the values on the actual images of characters. -/
def Presents (X : S.Extension) (T : LagrangianExtension k B) : Prop :=
  ∃ e : T.E ≃* X.C.U, (∀ a, scalar X.C (e a) = T.form.q a) ∧ ∀ χ, e (T.mark χ) = X.chars χ

theorem Extension.presentation (X : S.Extension) :
    ∃ T : LagrangianExtension k B, Presents X T := by
  let J := FusionModel.inclusion (k := k)
  let M := J.objPreimage X.C
  let e : M.G ≃* X.C.U := (lines M).trans (unitEquiv (J.objObjPreimageIso X.C))
  have q (x : M.G) : scalar X.C (e x) = M.quadratic.form.q x :=
    (q_map (J.objObjPreimageIso X.C).hom _).trans (q_lines M x)
  let i := e.symm.toMonoidHom.comp X.chars
  have inj : Function.Injective i := e.symm.injective.comp X.chars_injective
  have iso (χ : B →* kˣ) : M.quadratic.form.q (i χ) = 1 := by
    rw [← q,show e (i χ) = X.chars χ from e.apply_symm_apply _,X.chars_scalar]
  have sz : Nat.card M.G = Nat.card B ^ 2 :=
    (Nat.card_congr e.toEquiv).trans ((S.dimension_iff _ X.nd).mp X.centralizer)
  have m : M.quadratic.form.IsMetric := by
    intro x h
    apply e.injective
    rw [map_one]
    apply (metric_iff _).mpr X.nd
    intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [polarization,← map_mul,q,q,q]
    exact h z
  exact ⟨LagrangianExtension.fromMark M.quadratic.form i m inj iso sz,e,q,fun χ => by
    rw [LagrangianExtension.fromMark_mark]
    exact e.apply_symm_apply _⟩

theorem realize (S : Base k B) (T : LagrangianExtension k B) :
    ∃ X : S.Extension, Presents X T := by
  let q : quadraticForms T.E kˣ := ⟨T.form.q,T.form.inv,T.form.polar_mul⟩
  obtain ⟨v,d⟩ := exists_cocycle q
  let M : AbelianThreeCocycle.FusionModel k := ⟨T.E,v⟩
  let e : T.E ≃* M.category.U := lines M
  have h (x : T.E) : scalar M.category (e x) = T.form.q x := (q_lines M x).trans (d x)
  let p : S.P.U →* M.category.U :=
    e.toMonoidHom.comp (T.mark.comp S.label.symm.toMonoidHom)
  have w (x : S.P.U) : scalar M.category (p x) = scalar S.P x :=
    (h _).trans ((T.isotropic _ (T.mark_degree _)).trans (S.trivial x).symm)
  obtain ⟨i,t⟩ := exists_embedding p w
    (e.injective.comp (T.mark_injective.comp S.label.symm.injective))
  let : BraidedCategory M.category.carrier := M.category.braiding
  have nd : IsMugerNondegenerate M.category.carrier := by
    apply (metric_iff M.category).mp
    intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    suffices a : y = 1 by rw [a,map_one]
    apply T.metric
    intro z
    rw [polarization,← h,← h,← h,map_mul]
    exact hx (e z)
  have sz : Nat.card M.category.U = Nat.card B ^ 2 :=
    (Nat.card_congr e.toEquiv).symm.trans T.size
  let X : S.Extension := ⟨M.category,i,nd,(S.dimension_iff i nd).mpr sz⟩
  refine ⟨X,e,h,fun χ => ?_⟩
  change e (T.mark χ) = units (hom (C := S.P) (D := M.category) i) (S.label χ)
  rw [t]
  exact congrArg (fun a => e (T.mark a)) (S.label.symm_apply_apply χ).symm

end Base
end CatLib.PointedBraidedFusion
