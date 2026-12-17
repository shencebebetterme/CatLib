/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:17:26 +08:00
-/
module

public import CatLib.Models.GradedVec.Pushforward
public import CatLib.Models.GradedVec.UnitVectors

/-! # Pushforward of a line and of the tensor unit

A diagram concentrated in degree a is sent to one concentrated in f(a).
This applies both to the model lines and to Mathlib's convolution unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.Pushforward
open CategoryTheory MonoidalCategory Limits
open scoped Classical
universe u
variable {k G H : Type u} [Field k] (f : G → H)

section
variable (X : (Discrete G ⥤ ModuleCat.{u} k)) (Y : (Discrete H ⥤ ModuleCat.{u} k)) (a : G) (e : Y.obj ⟨f a⟩ ≅ X.obj ⟨a⟩)
include a e

/-- Inclusion of a single supported fibre. -/
def singleHom : Y ⟶ (diagram (k := k) f).obj X :=
  Discrete.natTrans fun ⟨h⟩ => if p : f a = h then eqToHom (congrArg (fun i => Y.obj ⟨i⟩) p.symm) ≫
    e.hom ≫ inj f X p else 0

@[simp] theorem singleHom_apply (x : Y.obj ⟨f a⟩) :
    (singleHom f X Y a e).app ⟨f a⟩ x = inj f X rfl (e.hom x) := by
  simp [singleHom, Discrete.natTrans]

def singleInv : (diagram (k := k) f).obj X ⟶ Y :=
  Discrete.natTrans fun ⟨_⟩ => desc f X fun i p => if q : i=a then
    eqToHom (congrArg (fun g => X.obj ⟨g⟩) q) ≫ e.inv ≫
      eqToHom (congrArg (fun g => Y.obj ⟨g⟩) ((congrArg f q).symm.trans p)) else 0

@[simp] theorem singleInv_inj (x : X.obj ⟨a⟩) :
    (singleInv f X Y a e).app ⟨f a⟩ (inj f X rfl x) = e.inv x := by
  change desc _ _ _ _ = _
  rw [desc_inj]
  simp

/-- An isomorphism on the only supported fibre induces an isomorphism with the pushforward. -/
def singleIso (hx : ∀ i : G, i ≠ a → IsZero (X.obj ⟨i⟩))
    (hy : ∀ i : H, i ≠ f a → IsZero (Y.obj ⟨i⟩)) :
    Y ≅ (diagram (k := k) f).obj X where
  hom := singleHom f X Y a e
  inv := singleInv f X Y a e
  hom_inv_id := by
    apply NatTrans.ext
    funext ⟨h⟩
    by_cases p : h = f a
    · subst h
      apply ModuleCat.hom_ext
      ext x
      change (singleInv f X Y a e).app _ ((singleHom f X Y a e).app _ x) = x
      rw [singleHom_apply, singleInv_inj, ← ModuleCat.comp_apply, e.hom_inv_id]
      rfl
    · exact (hy h p).eq_of_src _ _
  inv_hom_id := by
    apply NatTrans.ext
    funext ⟨h⟩
    apply ModuleCat.hom_ext
    ext v
    change (singleHom f X Y a e).app _ ((singleInv f X Y a e).app _ v) = v
    induction v using induction f X h with
    | zero => simp
    | add _ _ ih ih' => simp_all
    | single i hi x =>
      by_cases q : i = a
      · subst i; subst h
        rw [singleInv_inj, singleHom_apply]
        exact congrArg (inj f X rfl) (congr($(e.inv_hom_id) x))
      · let := ModuleCat.isZero_iff_subsingleton.mp (hx i q)
        simp [Subsingleton.elim x 0]

end

/-- The degree-a line is carried to the degree-f(a) line. -/
def lineIso (a : G) : line k (f a) ≅ (functor f).obj (line k a) :=
  ObjectProperty.isoMk _ (singleIso f (line k a).obj (line k (f a)).obj a
    (lineSelf k (f a) ≪≫ (lineSelf k a).symm)
    (fun _ hi => ModuleCat.isZero_iff_subsingleton.mpr (line_off k hi.symm))
    (fun _ hi => ModuleCat.isZero_iff_subsingleton.mpr (line_off k hi.symm)))

section
variable [Group G] [Group H] (F : G →* H)
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive

/-- The canonical unit isomorphism of the grading pushforward. -/
def unitIso : 𝟙_ ((Discrete H ⥤ ModuleCat.{u} k)) ≅ (diagram (k := k) F).obj (𝟙_ ((Discrete G ⥤ ModuleCat.{u} k))) :=
  singleIso F _ _ 1 (unitFiberIso F.map_one ≪≫ (unitFiberIso (k := k) (G := G) rfl).symm)
    (convolutionUnit_isZero k G) (fun h p => convolutionUnit_isZero k H h (by simpa using p))

@[simp] theorem unitIso_vector :
    (unitIso (k := k) F).hom.app ⟨1⟩ (unitVector (G := H) rfl) =
      inj F (𝟙_ ((Discrete G ⥤ ModuleCat.{u} k))) F.map_one (unitVector (G := G) rfl) := by
  have h {i : H} (p : F 1 = i) (q : i = 1) :
      (unitIso (k := k) F).hom.app ⟨i⟩ (unitVector q) =
        inj F (𝟙_ ((Discrete G ⥤ ModuleCat.{u} k))) p (unitVector (G := G) rfl) := by
    subst i
    rw [unitIso, singleIso, singleHom_apply]
    simp [unitVector]
  exact h _ _

end
end CatLib.GradedVec.Pushforward
