/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:42:37 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.TensorGauge

/-! # The degree-two subgroup for the identity

Naturality allows the two even faces to commute with one another, and likewise
for the two odd faces. The two degree-one gauge maps both land in the center.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable (A : TensorReassociation C)

/-- The untwisted identity. -/
def identity : A.Comparison A (𝟭 C) where
  μ X Y := Iso.refl _
  natural f g := by simp
  assoc X Y Z := by simp [left, right, A.map_id]

/-- On the identity, the outside gauge map is central by naturality in two variables. -/
theorem outside_central (u : Aut (𝟭 C)) (a : Aut (two A (𝟭 C))) :
    Commute (outside A (𝟭 C) u) a :=
  aut_ext fun X => (a.asIso.hom.naturality
    ((u.asIso.hom.app X.1, u.asIso.hom.app X.2) : X ⟶ X)).symm

theorem merge_identity (u : Aut (𝟭 C)) (X Y : C) :
    (merge (identity A) u).asIso.hom.app (X,Y) = u.asIso.hom.app (A.tensor X Y) := by
  change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  rw [id_comp, comp_id]
  rfl

/-- The inner gauge map is central by naturality of the gauge. -/
theorem merge_central (u : Aut (𝟭 C)) (a : Aut (two A (𝟭 C))) :
    Commute (merge (identity A) u) a := by
  apply aut_ext
  rintro ⟨X,Y⟩
  change _ ≫ (merge (identity A) u).asIso.hom.app (X,Y) =
    (merge (identity A) u).asIso.hom.app (X,Y) ≫ _
  rw [merge_identity]
  exact u.asIso.hom.naturality (a.asIso.hom.app (X,Y))

variable {A} (a b : Aut (two A (𝟭 C)))

theorem face21_identity (X Y Z : C) :
    (face21 (identity A) a).asIso.hom.app ((X,Y),Z) = a.asIso.hom.app (A.tensor X Y,Z) := by
  rw [face21_hom]
  change A.map (𝟙 _) (𝟙 _) ≫ _ ≫ A.map (𝟙 _) (𝟙 _) = _
  rw [A.map_id, A.map_id, id_comp, comp_id]

theorem odd_commute : Commute (face23 A (𝟭 C) a) (face21 (identity A) b) := by
  apply aut_ext
  rintro ⟨⟨X,Y⟩,Z⟩
  change (face21 (identity A) b).asIso.hom.app ((X,Y),Z) ≫
      (face23 A (𝟭 C) a).asIso.hom.app ((X,Y),Z) =
    (face23 A (𝟭 C) a).asIso.hom.app ((X,Y),Z) ≫ (face21 (identity A) b).asIso.hom.app ((X,Y),Z)
  rw [face21_identity, face23_hom]
  exact (b.asIso.hom.naturality
    ((a.asIso.hom.app (X,Y), 𝟙 Z) : (A.tensor X Y,Z) ⟶ (A.tensor X Y,Z))).symm

variable [A.Coherent]

theorem face22_identity (X Y Z : C) :
    (face22 (identity A) a).asIso.hom.app ((X,Y),Z) =
      A.α X Y Z ≫ a.asIso.hom.app (X,A.tensor Y Z) ≫ inv (A.α X Y Z) := by
  rw [face22_hom]
  change (_ ≫ A.map (𝟙 _) (𝟙 _)) ≫ _ ≫ A.map (𝟙 _) (𝟙 _) ≫ _ = _
  rw [A.map_id, A.map_id, id_comp, comp_id]
  rfl

theorem even_commute : Commute (face20 A (𝟭 C) a) (face22 (identity A) b) := by
  apply aut_ext
  rintro ⟨⟨X,Y⟩,Z⟩
  change (face22 (identity A) b).asIso.hom.app ((X,Y),Z) ≫
      (face20 A (𝟭 C) a).asIso.hom.app ((X,Y),Z) =
    (face20 A (𝟭 C) a).asIso.hom.app ((X,Y),Z) ≫ (face22 (identity A) b).asIso.hom.app ((X,Y),Z)
  rw [face22_identity, face20_hom]
  simp only [CategoryTheory.Functor.id_obj, assoc, IsIso.inv_hom_id_assoc]
  have h : A.left X (a.asIso.hom.app (Y,Z)) ≫ b.asIso.hom.app (X,A.tensor Y Z) =
      b.asIso.hom.app (X,A.tensor Y Z) ≫ A.left X (a.asIso.hom.app (Y,Z)) :=
    b.asIso.hom.naturality ((𝟙 X, a.asIso.hom.app (Y,Z)) : (X,A.tensor Y Z) ⟶ (X,A.tensor Y Z))
  rw [reassoc_of% h]

variable (A)

/-- Product of the even faces, a homomorphism in this case. -/
def even : Aut (two A (𝟭 C)) →* Aut (three A (𝟭 C)) where
  toFun a := face20 A (𝟭 C) a * face22 (identity A) a
  map_one' := by simp
  map_mul' a b := by rw [map_mul, map_mul, (even_commute b a).mul_mul_mul_comm]

/-- Product of the odd faces. -/
def odd : Aut (two A (𝟭 C)) →* Aut (three A (𝟭 C)) where
  toFun a := face23 A (𝟭 C) a * face21 (identity A) a
  map_one' := by simp
  map_mul' a b := by rw [map_mul, map_mul, (odd_commute b a).mul_mul_mul_comm]

/-- The subgroup `z²(id)`. -/
def twoCycles : Subgroup (Aut (two A (𝟭 C))) := (even A).eqLocus (odd A)

theorem mem_twoCycles : a ∈ twoCycles A ↔ TwoCycle (identity A) a := Iff.rfl

end CatLib.Twisting
