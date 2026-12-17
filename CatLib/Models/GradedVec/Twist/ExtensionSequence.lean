/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:23:29 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.SplitExtension

/-! # The exact sequence comparing metric and ordinary extensions -/

@[expose] public section
noncomputable section
namespace CatLib
open AbelianThreeCocycle Multiplicative
open scoped Classical
attribute [local instance] rootableByUnitsOfIsAlgClosed
universe u
variable {B k : Type u} [CommGroup B] [Field k] [Finite B] {β γ : B → B → B → kˣ}
open ExtensionH2 ScalarCocycle
namespace LagrangianExtension
variable [IsAlgClosed k] [CharZero k] (X Y : LagrangianExtension k B)
set_option backward.isDefEq.respectTransparency false

theorem split_iff_braiding :
    X.ordinary = 1 ↔ ∃ c : B → B → kˣ, Laws X.twist c := by
  rw [X.ordinary_one_iff]
  constructor
  · rintro ⟨s⟩
    obtain ⟨d,v,_⟩ := X.realizes.crossing
    let w : cocycles X.E kˣ := ⟨(_,_),v⟩
    have a := (AbelianThreeCocycle.pull s.toMonoidHom w).property
    change Laws (fun x y z => X.twist (X.p (s x)) (X.p (s y)) (X.p (s z)))
      (fun x y => d (s x) (X.p (s y))) at a
    have b (x : B) : X.p (s x) = x := s.rightInverse_rightHom x
    exact ⟨fun x => d (s x),by simpa only [b] using a⟩
  · rintro ⟨c,h⟩
    obtain ⟨i,p,_⟩ := X.equivalent_extension h.pentagon X.realizes.normalized h.soft X.realizes
    let f := i.symm.toMonoidHom.comp h.sectionHom
    refine ⟨⟨f,fun x => ?_⟩⟩
    change X.p (i.symm (h.sectionHom x)) = x
    rw [← p,i.apply_symm_apply]
    rfl

def fromForms (k B : Type u) [Field k] [CommGroup B] [Finite B] [IsAlgClosed k] [CharZero k] :
    quadraticForms B kˣ →* Classes k B :=
  (softEquiv k B).symm.toMonoidHom.comp (MonoidHom.mk' forgetBraiding forgetBraiding_mul)

theorem fromForms_eq (q : quadraticForms B kˣ) :
    softEquiv k B (fromForms k B q) = forgetBraiding q :=
  (softEquiv k B).apply_symm_apply _

theorem ker_fromForms : (fromForms k B).ker = (bicharacterTrace k B).range := by
  ext q
  rw [MonoidHom.mem_ker,← (softEquiv k B).injective.eq_iff,fromForms_eq,map_one,
    forgetBraiding_one_iff]

theorem range_fromForms : (fromForms k B).range = (forget k B).ker := by
  ext a
  induction a using Quotient.inductionOn with
  | _ X =>
    change (∃ q, fromForms k B q = X.classOf) ↔ X.ordinary = 1
    rw [X.split_iff_braiding]
    constructor
    · rintro ⟨q,h⟩
      have e : forgetBraiding q = X.invariant :=
        (fromForms_eq q).symm.trans (congrArg (softEquiv k B) h)
      obtain ⟨v,d⟩ := exists_cocycle q
      rw [← show diagonal B kˣ v = q from Subtype.ext (funext d),forgetBraiding_apply] at e
      have c : X.realizes.cocycle.cohomologyClass = (Laws.pentagon v.property).cohomologyClass :=
        congrArg (fun x => x.val.toAdd) e.symm
      obtain ⟨j,t⟩ := (X.realizes.cocycle.cohomologyClass_eq_iff
        (Laws.pentagon v.property)).mp c
      have a := (v * boundary B kˣ j).property
      have eq : (v * boundary B kˣ j).val.1 = X.twist :=
        (funext fun x => funext fun y => funext (t x y)).symm
      change Laws (v * boundary B kˣ j).val.1 (v * boundary B kˣ j).val.2 at a
      rw [eq] at a
      exact ⟨_,a⟩
    · rintro ⟨c,h⟩
      let v : cocycles B kˣ := ⟨(X.twist,c),h⟩
      refine ⟨diagonal B kˣ v,(softEquiv k B).injective ?_⟩
      rw [fromForms_eq,forgetBraiding_apply]
      rfl

/-- Lemma 3.4.4. The kernel functor in its quadratic presentation. -/
def kernelIso (k B : Type u) [Field k] [CommGroup B] [Finite B] [IsAlgClosed k] [CharZero k] :
    (quadraticForms B kˣ ⧸ (bicharacterTrace k B).range) ≃* (forget k B).ker := by
  rw [← ker_fromForms,← range_fromForms]
  exact QuotientGroup.quotientKerEquivRange _

/-- Theorem 3.4.7 with the kernel presented by quadratic forms modulo
bilinear diagonals and obstruction group the dual of B[2]. -/
theorem extension_sequence :
    (bicharacterTrace k B).range = (fromForms k B).ker ∧
    (fromForms k B).range = (forget k B).ker ∧
    (forget k B).range = (SelfDualExt.obstruction k B).ker ∧
    Function.Surjective (SelfDualExt.obstruction k B) :=
  ⟨ker_fromForms.symm,range_fromForms,range_forget,SelfDualExt.obstruction_surjective⟩

end LagrangianExtension
end CatLib
