/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:47:11 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.FieldTransport

/-!
# Transporting the fibers of superization

Suppose every ordinary Witt class lying over a specified super-Witt model
can be represented by an actual minimal extension. Realize the model,
obtain the extension in the other field, then transport it back. This
also identifies the two kernels, without assuming injectivity of the
map between super-Witt groups.

Part of quantum-topology 4934c65, R0765, copyright 2026 Anthropic PBC,
Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- Every class over a specified model is attained by a minimal extension. -/
def RealizesFibers (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] : Prop :=
  ∀ (B : Model k) (a : WittGroup k), baseChange k a = classOf B →
    ∃ (U : Witt.Model k) (i : LinearBraidedEmbedding k B.C U.C),
      IsMinimalExtension B U i ∧ Witt.classOf U = a

variable {K : Type} {L M : Type*} [Field K] [Field L] [Field M]
    [IsAlgClosed K] [IsAlgClosed L] [IsAlgClosed M] [CharZero L] [CharZero M]
    [Algebra K L] [Algebra K M]
    (g : Witt.Comparison K L M) (u : Witt.Comparison K M L)
    (h : u.equiv = g.equiv.symm) (f : ∀ X : Model L, Realization K M X)
    (l : RealizesFibers M)

include u h l in
theorem lift_of_realization {B : Model L} (x : Realization K M B) (a : WittGroup L)
    (t : baseChange M (g.equiv a) = classOf x.model) :
    ∃ (U : Witt.Model L) (i : LinearBraidedEmbedding L B.C U.C),
      IsMinimalExtension B U i ∧ Witt.classOf U = a := by
  obtain ⟨V,j,hj,eq⟩ := l _ _ t
  obtain ⟨U,i,hi,eq'⟩ := x.symm.minimal (U:=V) u j hj
  rw [eq,h,g.equiv.symm_apply_apply] at eq'
  exact ⟨U,i,hi,eq'.symm⟩

include u h f l in
theorem realization_iff (B : Model L) (a : WittGroup L) :
    baseChange M (g.equiv a) = classOf (f B).model ↔ baseChange L a = classOf B := by
  constructor
  · intro t
    obtain ⟨U,i,hi,e⟩ := lift_of_realization g u h l (f B) a t
    rw [← e,baseChange_of_minimalExtension i hi]
  · intro t
    rw [← Realization.map_baseChange g f,t,Realization.hom_classOf]

include g u h f l in
theorem RealizesFibers.transfer : RealizesFibers L :=
  fun B a t => lift_of_realization g u h l (f B) a ((realization_iff g u h f l B a).mpr t)

include u h f l in
theorem map_ker :
    (baseChange L).ker.map g.equiv.toAddMonoidHom = (baseChange M).ker := by
  have z : classOf (f (sVec L)).model = 0 := by
    rw [← Realization.hom_classOf g f,sVec_zero,map_zero]
  ext a
  obtain ⟨b,rfl⟩ := g.equiv.surjective a
  have t := realization_iff g u h f l (sVec L) b
  rw [sVec_zero,z] at t
  constructor
  · rintro ⟨x,hx,q⟩
    rw [g.equiv.injective q] at hx
    exact t.mpr hx
  · intro b'
    exact ⟨b,t.mp b',rfl⟩

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- A minimal extension exists in every coefficient universe. -/
theorem Model.exists_minimalExtension_over (X : Model k) :
    ∃ (T : Witt.Model k) (i : LinearBraidedEmbedding k X.C T.C), IsMinimalExtension X T i := by
  obtain ⟨K,b,c,d,⟨e⟩⟩ := BraidedBaseChange.exists_small_field k
  let := (BraidedBaseChange.scalarMap e).toAlgebra
  let f (U : Witt.Model k) : Witt.SmallForm K U := (Witt.SmallForm.exists_form e rfl U).some
  obtain ⟨x⟩ := Realization.exists_descent e rfl X
  obtain ⟨U,i,hi⟩ := x.model.exists_minimalExtension_small
  obtain ⟨T,j,hj,_⟩ := x.symm.minimal (Witt.SmallForm.up f e rfl) i hi
  exact ⟨T,j,hj⟩

theorem Model.exists_lift_over (X : Model k) :
    ∃ T : Witt.Model k, baseChange k (Witt.classOf T) = classOf X := by
  obtain ⟨T,i,m⟩ := X.exists_minimalExtension_over
  exact ⟨T,baseChange_of_minimalExtension i m⟩

/-- Superization is surjective over an arbitrary algebraically
closed field of characteristic zero. -/
theorem baseChange_surjective_over : Function.Surjective (baseChange k) := by
  intro x
  obtain ⟨X,rfl⟩ := classOf_surjective_over x
  obtain ⟨T,h⟩ := X.exists_lift_over
  exact ⟨Witt.classOf T,h⟩

end CatLib.SuperWitt
