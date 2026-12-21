/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:42:30 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.Intertwining

/-! # The unitary and positive factors of an invertible arrow -/
@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
variable {X Y Z W : C}

section
variable {A : Type*} [Category* A] [DaggerCategory A] {U V : A}

def adjointIso (e : U ≅ V) : V ≅ U where
  hom := dagger e.hom
  inv := dagger e.inv
  hom_inv_id := by rw [← DaggerCategory.dagger_comp,e.inv_hom_id,DaggerCategory.dagger_id]
  inv_hom_id := by rw [← DaggerCategory.dagger_comp,e.hom_inv_id,DaggerCategory.dagger_id]

theorem unitary_comp {T : A} {e : U ≅ V} {d : V ≅ T} (h : IsUnitaryIso e)
    (k : IsUnitaryIso d) : IsUnitaryIso (e ≪≫ d) := by
  unfold IsUnitaryIso at *
  simp [h,k]

theorem self_adjoint_inv {e : U ≅ U} (h : dagger e.hom = e.hom) :
    dagger e.inv = e.inv := by
  apply (cancel_epi e.hom).mp
  rw [e.hom_inv_id,← h,← DaggerCategory.dagger_comp,e.inv_hom_id,DaggerCategory.dagger_id]

end

theorem root_iso {p : X ⟶ X} (h : Positive p) [IsIso p] : IsIso (root h) := by
  let t := root h
  have a : t ≫ t ≫ inv p = 𝟙 _ := by rw [← Category.assoc,root_square,IsIso.hom_inv_id]
  have b : (inv p ≫ t) ≫ t = 𝟙 _ := by rw [Category.assoc,root_square,IsIso.inv_hom_id]
  have c : inv p ≫ t = t ≫ inv p := by
    calc
      _ = (inv p ≫ t) ≫ (t ≫ t ≫ inv p) := by rw [a,comp_id]
      _ = _ := by rw [← Category.assoc (inv p ≫ t),b,id_comp]
  exact ⟨t ≫ inv p,a,by rw [← c,b]⟩

def modulus (e : X ≅ Y) : X ≅ X := by
  letI : IsIso (e.hom ≫ dagger e.hom) := (e ≪≫ adjointIso e).isIso_hom
  letI := root_iso (positive_square e.hom)
  exact asIso (root (positive_square e.hom))

theorem modulus_positive (e : X ≅ Y) : Positive (modulus e).hom :=
  root_positive (positive_square e.hom)

@[reassoc] theorem modulus_square (e : X ≅ Y) :
    (modulus e).hom ≫ (modulus e).hom = e.hom ≫ dagger e.hom :=
  root_square (positive_square e.hom)

def phase (e : X ≅ Y) := (modulus e).symm ≪≫ e

theorem polar (e : X ≅ Y) : (modulus e).hom ≫ (phase e).hom = e.hom := by
  simp [phase]

theorem phase_unitary (e : X ≅ Y) : IsUnitaryIso (phase e) := by
  apply (cancel_epi (phase e).hom).mp
  rw [(phase e).hom_inv_id]
  change ((modulus e).inv ≫ e.hom) ≫ dagger ((modulus e).inv ≫ e.hom) = _
  rw [DaggerCategory.dagger_comp,self_adjoint_inv (modulus_positive e).adjoint,
    Category.assoc,← Category.assoc e.hom,← modulus_square]
  simp

theorem modulus_natural {e : X ≅ Y} {d : Z ≅ W} {i : X ⟶ Z} {j : Y ⟶ W}
    (h : i ≫ d.hom = e.hom ≫ j) (k : dagger i ≫ e.hom = d.hom ≫ dagger j) :
    i ≫ (modulus d).hom = (modulus e).hom ≫ i := by
  have t := congrArg dagger k
  simp only [DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger] at t
  symm
  apply (modulus_positive e).intertwine (modulus_positive d)
  rw [modulus_square,modulus_square,Category.assoc,t,← Category.assoc,← h,Category.assoc]

theorem phase_natural {e : X ≅ Y} {d : Z ≅ W} {i : X ⟶ Z} {j : Y ⟶ W}
    (h : i ≫ d.hom = e.hom ≫ j) (k : dagger i ≫ e.hom = d.hom ≫ dagger j) :
    i ≫ (phase d).hom = (phase e).hom ≫ j := by
  apply (cancel_epi (modulus e).hom).mp
  rw [← Category.assoc,← modulus_natural h k,Category.assoc,polar,h,← Category.assoc,polar]

end CatLib.CStarCategory
