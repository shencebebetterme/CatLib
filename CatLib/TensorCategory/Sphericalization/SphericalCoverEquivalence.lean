/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Sphericalization.SphericalCover

/-! # The two signs of sphericalization

The category of normalized lifts is equivalent, as a category, to two copies
of the underlying category. The equivalence splits each involution into its
two eigensummands. The forgetful image of a pair is its biproduct.
-/

@[expose] public section
noncomputable section
namespace CatLib.SphericalCover

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C] [RightRigidCategory C]
  (j : 𝟭 C ≅ doubleDual C)

def sign (A B : C) : A ⊞ B ⟶ A ⊞ B := biprod.map (𝟙 A) (-𝟙 B)

omit [Linear ℂ C] [MonoidalCategory C] [RightRigidCategory C] in
theorem sign_sq (A B : C) : sign A B ≫ sign A B = 𝟙 _ := by
  ext <;> simp [sign]

/-- The positive and negative summands of a pair with its diagonal involution. -/
def signedPair (P : C × C) : SphericalCover (fourthSquare j) :=
  ofInvolution j (P.1 ⊞ P.2) (sign P.1 P.2) (sign_sq P.1 P.2)

/-- The two entries select the positive and negative summands, respectively. -/
def pairFunctor : C × C ⥤ SphericalCover (fourthSquare j) where
  obj := signedPair j
  map {P Q} f := ⟨biprod.map f.1 f.2, (hom_iff j (X := signedPair j P) (Y := signedPair j Q) _).mpr (by
    simp only [signedPair, ofInvolution_involution]
    change biprod.map f.1 f.2 ≫ sign Q.1 Q.2 = sign P.1 P.2 ≫ biprod.map f.1 f.2
    ext <;> simp [sign, Category.assoc])⟩
  map_id P := Subtype.ext (by change biprod.map (𝟙 P.1) (𝟙 P.2) = 𝟙 (P.1 ⊞ P.2); ext <;> simp)
  map_comp {P Q R} f g := by
    apply Subtype.ext
    change biprod.map (f.1 ≫ g.1) (f.2 ≫ g.2) = biprod.map f.1 f.2 ≫ biprod.map g.1 g.2
    ext <;> simp

omit [MonoidalCategory C] [RightRigidCategory C] in
private theorem zero_of_neg {A B : C} (f : A ⟶ B) (h : -f = f) : f = 0 := by
  have z : (2 : ℂ) • f = 0 := by
    calc _ = f + f := by module
         _ = -f + f := congrArg (· + f) h.symm
         _ = _ := neg_add_cancel _
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

instance : (pairFunctor j).Full where
  map_surjective {P Q} f := by
    let g : P.1 ⊞ P.2 ⟶ Q.1 ⊞ Q.2 := f.1
    have h : g ≫ sign Q.1 Q.2 = sign P.1 P.2 ≫ g := by simpa [pairFunctor, signedPair, g] using (hom_iff j _).mp f.2
    have l := congrArg (fun a => biprod.inl ≫ a ≫ biprod.snd) h
    have r := congrArg (fun a => biprod.inr ≫ a ≫ biprod.fst) h
    simp [sign, Category.assoc] at l r
    have l0 := zero_of_neg (biprod.inl ≫ g ≫ biprod.snd) l
    have r0 := zero_of_neg (biprod.inr ≫ g ≫ biprod.fst) r.symm
    refine ⟨⟨biprod.inl ≫ g ≫ biprod.fst, biprod.inr ≫ g ≫ biprod.snd⟩, Subtype.ext ?_⟩
    change biprod.map _ _ = g
    ext <;> simp [Category.assoc, l0, r0]

instance : (pairFunctor j).Faithful where
  map_injective {P Q} {f g} h := by
    have e : biprod.map f.1 f.2 = biprod.map g.1 g.2 := congrArg Subtype.val h
    apply Prod.ext
    · simpa using congrArg (fun a => biprod.inl ≫ a ≫ biprod.fst) e
    · simpa using congrArg (fun a => biprod.inr ≫ a ≫ biprod.snd) e

omit [MonoidalCategory C] [RightRigidCategory C] in
private theorem split_involution {Y : C} (t : Y ⟶ Y) (ht : t ≫ t = 𝟙 Y) :
    ∃ (A B : C) (e : A ⊞ B ≅ Y), e.hom ≫ t = sign A B ≫ e.hom := by
  let l := kernel.ι (t - 𝟙 Y)
  let r := kernel.ι (t + 𝟙 Y)
  have lt : l ≫ t = l := by simpa [l, Preadditive.comp_sub, sub_eq_zero] using kernel.condition (t - 𝟙 Y)
  have rt : r ≫ t = -r := by
    apply eq_neg_of_add_eq_zero_left
    simpa [r, Preadditive.comp_add] using kernel.condition (t + 𝟙 Y)
  let a := kernel.lift (t - 𝟙 Y) ((2 : ℂ)⁻¹ • (𝟙 Y + t)) (by
    simp [Linear.smul_comp, Preadditive.comp_sub, Preadditive.add_comp, ht, add_comm])
  let b := kernel.lift (t + 𝟙 Y) ((2 : ℂ)⁻¹ • (𝟙 Y - t)) (by
    simp [Linear.smul_comp, Preadditive.comp_add, Preadditive.sub_comp, ht]
    module)
  have al : a ≫ l = (2 : ℂ)⁻¹ • (𝟙 Y + t) := kernel.lift_ι _ _ _
  have br : b ≫ r = (2 : ℂ)⁻¹ • (𝟙 Y - t) := kernel.lift_ι _ _ _
  have la : l ≫ a = 𝟙 _ := by
    apply (cancel_mono l).mp
    rw [Category.assoc, al, Linear.comp_smul, Preadditive.comp_add, Category.comp_id, lt, Category.id_comp]
    module
  have rb : r ≫ b = 𝟙 _ := by
    apply (cancel_mono r).mp
    rw [Category.assoc, br, Linear.comp_smul, Preadditive.comp_sub, Category.comp_id, rt, Category.id_comp]
    module
  have lb : l ≫ b = 0 := by
    apply (cancel_mono r).mp
    simp [Category.assoc, br, Linear.comp_smul, Preadditive.comp_sub, lt]
  have ra : r ≫ a = 0 := by
    apply (cancel_mono l).mp
    simp [Category.assoc, al, Linear.comp_smul, Preadditive.comp_add, rt]
  let e : kernel (t - 𝟙 Y) ⊞ kernel (t + 𝟙 Y) ≅ Y :=
    ⟨biprod.desc l r, biprod.lift a b, by ext <;> simp [Category.assoc, la, lb, ra, rb], by
      rw [biprod.lift_desc, al, br]; module⟩
  refine ⟨_, _, e, ?_⟩
  apply biprod.hom_ext'
  · simpa [e, sign] using lt
  · simpa [e, sign] using rt

instance : (pairFunctor j).EssSurj where
  mem_essImage Y := by
    obtain ⟨A, B, e, comm⟩ := split_involution (involution j Y) (involution_sq j Y)
    refine ⟨⟨A, B⟩, ⟨isoMk e ((hom_iff j _).mpr ?_)⟩⟩
    simpa [pairFunctor, signedPair] using comm

/-- Splitting the two eigensummands identifies the entire category of lifts with pairs. -/
def pairEquivalence : C × C ≌ SphericalCover (fourthSquare j) := by
  let : (pairFunctor j).IsEquivalence := {}
  exact (pairFunctor j).asEquivalence

end CatLib.SphericalCover
