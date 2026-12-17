/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:23:09 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Rigidity.Restriction
public import CatLib.TwoCategory.Structural.Rigidity.Choices

/-! # Strict extension of a specified neutral pentagonator

A monoidal lift on a subgroup can be made the strict inclusion by
changing the ambient pentagonator by a normalized coboundary. This
upgrades a cohomological restriction condition to equality of the
entire neutral modification. The ambient gauge classes of extensions
form a torsor for the kernel of restriction whenever nonempty.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural.Rigidity
open Pointed Pointed.Pentagon
open scoped Classical

universe u
variable {G H A : Type*} [Group G] [Group H] [CommGroup A]
  {i : G →* H} {M : Model G A} {N : Model H A}

/-- The scalar components determine a model. -/
theorem scalar_ext {L : Model G A} (h : M.scalar = L.scalar) : M = L := by
  apply Model.ext
  rw [← pentagonator_coefficient M.pentagon,← pentagonator_coefficient L.pentagon]
  exact congrArg pentagonator h

/-- A model on the larger group with the prescribed restriction on the nose. -/
abbrev Extension (i : G →* H) (M : Model G A) := {N : Model H A // restrict i N = M}

/-- A literal extension comes with a monoidal inclusion whose comparison
modification is the identity. -/
def inclusion (X : Extension i M) : Gauge M X.val i :=
  Gauge.ofCochain (j := fun _ _ _ => 1) ⟨by intros; rfl,by intros; rfl,by intros; rfl⟩
    (by
      intro a b c d
      simpa [fourCoboundary] using congrArg (fun N : Model G A => N.scalar a b c d)
        X.property.symm)

/-- Strictify the restriction of an ambient twist by extending the inverse
comparison cochain. Only a set-theoretic left inverse on labels is needed. -/
theorem strictify (hi : Function.Injective i) (F : Gauge M N i) :
    ∃ X : Extension i M, Nonempty (Gauge N X.val (MonoidHom.id H)) := by
  let t := Function.invFun i
  have ti : Function.LeftInverse t i := Function.leftInverse_invFun hi
  have unit : t 1 = 1 := by simpa only [map_one] using ti 1
  let v (a b c : H) := F.iso.scalar (t a) (t b) (t c)
  let j (a b c : H) := (v a b c)⁻¹
  have n : IsNormalizedAssociator j := by
    constructor <;> intros <;>
      simp [j,v,unit,F.normalized.left,F.normalized.middle,F.normalized.right]
  let P := Model.twist (cocycle_shift N.cocycle j) (normalized_shift N.normalized n)
  have e : restrict i P = M := by
    apply scalar_ext
    funext a b c d
    change shift N.scalar j (i a) (i b) (i c) (i d) = M.scalar a b c d
    rw [F.boundary,shift,show fourCoboundary j (i a) (i b) (i c) (i d) = _ from
      fourCoboundary_inv v _ _ _ _,div_inv_eq_mul]
    simp only [fourCoboundary,v,← map_mul,ti _]
  exact ⟨⟨P,e⟩,⟨Gauge.ofCochain n (fun _ _ _ _ => (div_mul_cancel _ _).symm)⟩⟩

section Classification
variable {G H A : Type u} [Group G] [Group H] [CommGroup A] {i : G →* H} {M : Model G A}

/-- The exact obstruction to extending all four-variable components
of the given neutral modification, with strict agreement on the subgroup. -/
theorem extension_iff (hi : Function.Injective i) (M : Model G A) :
    Nonempty (Extension i M) ↔ obstruction i M = 0 := by
  rw [obstruction_zero_iff]
  constructor
  · rintro ⟨X⟩
    exact ⟨X.val,⟨inclusion X⟩⟩
  · rintro ⟨N,⟨F⟩⟩
    exact ⟨(strictify hi F).choose⟩

/-- Ambient gauge equivalences are allowed to act on the neutral comparison.
This counts extensions without a fixed trivialization of the equivalence on G. -/
def extensionSetoid (i : G →* H) (M : Model G A) : Setoid (Extension i M) :=
  Setoid.comap Subtype.val (gaugeSetoid H A)

abbrev Fibre (i : G →* H) (M : Model G A) :=
  {x : Fourth H A // restriction A i x = M.cocycle.cohomologyClass}

/-- Gauge classes of literal extensions are precisely the fibre in cohomology. -/
def extensionClasses (hi : Function.Injective i) (M : Model G A) :
    Quotient (extensionSetoid i M) ≃ Fibre i M := by
  let c (X : Extension i M) : Fibre i M :=
    ⟨X.val.cocycle.cohomologyClass,(restriction_apply i X.val.cocycle).trans
      ((gauge_iff _ _ _).mp ⟨inclusion X⟩).symm⟩
  let q : Quotient (extensionSetoid i M) → Fibre i M :=
    Quotient.lift c (fun X Y h => Subtype.ext ((fixed_iff X.val Y.val).mp h))
  apply Equiv.ofBijective q
  constructor
  · intro X Y
    induction X using Quotient.inductionOn with | _ X =>
      induction Y using Quotient.inductionOn with | _ Y =>
        intro h
        exact Quotient.sound ((fixed_iff X.val Y.val).mpr (congrArg Subtype.val h))
  · rintro ⟨x,hx⟩
    obtain ⟨_,h,n,rfl⟩ := normalized_representative x
    rw [restriction_apply] at hx
    obtain ⟨F⟩ := (gauge_iff M (Model.twist h n) i).mpr hx.symm
    obtain ⟨X,e⟩ := strictify hi F
    exact ⟨Quotient.mk _ X,Subtype.ext ((fixed_iff _ _).mp e).symm⟩

/-- Choosing a base extension identifies the fibre with the restriction kernel. -/
def translate (x : Fibre i M) : Fibre i M ≃ (restriction A i).ker where
  toFun y := ⟨y.val - x.val,by
    change restriction A i (y.val - x.val) = 0
    rw [map_sub,y.property,x.property,sub_self]⟩
  invFun z := ⟨z.val + x.val,by
    have hz : restriction A i z.val = 0 := z.property
    rw [map_add,hz,zero_add,x.property]⟩
  left_inv _ := Subtype.ext (sub_add_cancel _ _)
  right_inv _ := Subtype.ext (add_sub_cancel_right _ _)

/-- In the unobstructed case, classification by the kernel of restriction. -/
def extensionKernel (hi : Function.Injective i) (X : Extension i M) :
    Quotient (extensionSetoid i M) ≃ (restriction A i).ker :=
  (extensionClasses hi M).trans (translate (extensionClasses hi M (Quotient.mk _ X)))

/-- For a finite ambient group and algebraically closed ground field, there
are only finitely many extensions up to ambient identity-degree gauge. -/
theorem finite_extensions {k : Type u} [Field k] [IsAlgClosed k] [Finite H]
    (hi : Function.Injective i) (X : Model G kˣ) : Finite (Quotient (extensionSetoid i X)) := by
  let := finite_four_cohomology H k
  exact Finite.of_equiv _ (extensionClasses hi X).symm

end Classification
end CatLib.TwoCategory.Structural.Rigidity
