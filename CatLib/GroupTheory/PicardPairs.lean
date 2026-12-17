/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:51:37 +08:00
-/
module

public import CatLib.GroupTheory.PicardSubgroup

/-! # Nondegenerate bicharacters and pointed Picard parameters -/

@[expose] public section
noncomputable section
namespace CatLib.PointedPicard
open AbelianThreeCocycle
open scoped Classical
attribute [local instance] finiteCharacters
variable {G k : Type*} [CommGroup G] [Field k] {q : quadraticForms G kˣ}

/-- A subgroup with a perfect bicharacter having diagonal q.
The character associated with b is x ↦ β(x,b). -/
structure Pair (q : quadraticForms G kˣ) where
  B : Subgroup G
  β : B ≃* (B →* kˣ)
  diag (b : B) : β b b = q.val b

theorem Pair.admissible (P : Pair q) :
    Admissible (subform q P.B) P.β.symm.toMonoidHom := by
  intro χ
  obtain ⟨x,rfl⟩ := P.β.surjective χ
  change P.β x (P.β.symm (P.β x)) = q.val (P.β.symm (P.β x))
  rw [P.β.symm_apply_apply,P.diag]

variable [Finite G] [IsAlgClosed k] [CharZero k]

def Pair.element (P : Pair q) : fixed q :=
  induce q P.B P.admissible.element

/-- Equation (84). -/
theorem Pair.formula (P : Pair q) (χ : G →* kˣ) :
    shift P.element χ = (P.β.symm (χ.domRestrict P.B)).val := by
  rw [element,shift_induce,shift_element]
  rfl

theorem Pair.support (P : Pair q) : (shift P.element).range = P.B := by
  apply le_antisymm
  · exact (mem_induce_iff _).mp ⟨P.admissible.element,rfl⟩
  · intro b hb
    let y : P.B := ⟨b,hb⟩
    obtain ⟨χ,h⟩ := MonoidHom.domRestrict_surjective k P.B (P.β y)
    refine ⟨χ,?_⟩
    rw [P.formula,show χ.domRestrict P.B = P.β y from h,P.β.symm_apply_apply]

theorem Pair.injective : Function.Injective (Pair.element (q := q)) := by
  intro P Q e
  have hb := P.support.symm.trans ((congrArg (fun g => (shift g).range) e).trans Q.support)
  cases P with | mk B f hf =>
    cases Q with | mk C g hg =>
      change B = C at hb
      subst C
      have t := induce_injective q B e
      have w := congrArg shift t
      dsimp only at w
      rw [shift_element,shift_element] at w
      have j : f.symm = g.symm := MulEquiv.ext (fun χ => DFunLike.congr_fun w χ)
      have : f = g := congrArg MulEquiv.symm j
      subst g
      rfl

theorem Pair.surjective : Function.Surjective (Pair.element (q := q)) := by
  intro g
  let B := (shift g).range
  obtain ⟨m,e⟩ := (mem_induce_iff (B := B) g).mpr le_rfl
  have sur : Function.Surjective (shift m) := by
    rintro ⟨b,χ,rfl⟩
    refine ⟨χ.domRestrict B,Subtype.ext ?_⟩
    exact (shift_induce q B m χ).symm.trans (DFunLike.congr_fun (congrArg shift e) χ)
  have bij := (Nat.bijective_iff_surjective_and_card _).mpr
    ⟨sur,CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity B k⟩
  let f := MulEquiv.ofBijective (shift m) bij
  let P : Pair q := ⟨B,f.symm,fun x => by
    obtain ⟨χ,rfl⟩ := f.surjective x
    rw [f.symm_apply_apply]
    exact PointedPicard.admissible m χ⟩
  refine ⟨P,?_⟩
  apply shift_injective
  apply MonoidHom.ext
  intro χ
  rw [P.formula]
  exact (shift_induce q B m χ).symm.trans (DFunLike.congr_fun (congrArg shift e) χ)

def pairEquiv (q : quadraticForms G kˣ) : Pair q ≃ fixed q :=
  Equiv.ofBijective Pair.element ⟨Pair.injective,Pair.surjective⟩

/-- The boundary is an isomorphism when the polarization is nondegenerate. -/
theorem boundary_bijective (nd : Function.Injective (bilinear q)) :
    Function.Bijective (boundary q) := by
  let e := MulEquiv.ofBijective (bilinear q) ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨nd,(CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G k).symm⟩)
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro g h
    apply shift_injective
    apply MonoidHom.ext
    intro χ
    obtain ⟨x,rfl⟩ := e.surjective χ
    exact (ker_iff g).mp h x
  · intro g
    let f := (MonoidHom.id G / g.val.toMonoidHom).comp e.symm.toMonoidHom
    have v (x : G) : f (bilinear q x) = x / g.val x :=
      congrArg (MonoidHom.id G / g.val.toMonoidHom) (e.symm_apply_apply x)
    have h : Admissible q f := by
      intro χ
      obtain ⟨x,rfl⟩ := e.surjective χ
      change bilinear q x (f (bilinear q x)) = q.val (f (bilinear q x))
      rw [v,div_eq_mul_inv,q_mul,map_mul,q.property.1,g.property,bilinear_self]
      ac_rfl
    refine ⟨h.element,Subtype.ext (MulEquiv.ext fun x => ?_)⟩
    rw [boundary_apply,shift_element,v,div_div_cancel]

end CatLib.PointedPicard
