/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:50:11 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.GeneratorExtension

/-! # Recognition of tensor and braided structures from one self-dual generator -/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory Category
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option backward.defeqAttrib.useBackward true
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [FusionCategory k C] [Category* D] [FusionCategory k D]
    {F : C ⥤ D} [F.Additive] [F.Linear k] {X Y : C} {X' Y' : D}
    {P : TensorLink F X X'} {Q : TensorLink F Y Y'}
open ChannelComparison.Labels
set_option backward.isDefEq.respectTransparency false

variable (e : 𝟙_ D ≅ F.obj (𝟙_ C))
    (u : curriedTensorPre F ≅ curriedTensorPost F)
local notation "m" => fun A B => Iso.app (Iso.app u A) B

omit [IsAlgClosed k] [F.Linear k] in
theorem association_of_family {I : Type*} (V : I → C)
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (V n)))
    (t : ∀ A n m',
    (m A (V n)).hom ▷ F.obj (V m') ≫ (m (A ⊗ V n) (V m')).hom ≫
      F.map (α_ A (V n) (V m')).hom =
      (α_ _ _ _).hom ≫ F.obj A ◁ (m (V n) (V m')).hom ≫ (m A (V n ⊗ V m')).hom) (A B T : C) :
    (m A B).hom ▷ F.obj T ≫ (m (A ⊗ B) T).hom ≫ F.map (α_ A B T).hom =
      (α_ _ _ _).hom ≫ F.obj A ◁ (m B T).hom ≫ (m A (B ⊗ T)).hom := by
  apply test_family V cover (F ⋙ tensorLeft (F.obj A) ⋙ tensorRight (F.obj T))
  intro n g
  apply test_family V cover (F ⋙ tensorLeft (F.obj A ⊗ F.obj (V n)))
  intro j h
  have l := TensorComparison.left_natural F u (𝟙 A) g h
  have r := TensorComparison.right_natural F u (𝟙 A) g h
  have a := associator_naturality (𝟙 A) g h
  simp only [F.map_id,id_tensorHom] at l r a
  change (F.obj A ⊗ F.obj (V n)) ◁ F.map h ≫ (F.obj A ◁ F.map g) ▷ F.obj T ≫ _ =
    (F.obj A ⊗ F.obj (V n)) ◁ F.map h ≫ (F.obj A ◁ F.map g) ▷ F.obj T ≫ _
  rw [← tensorHom_def'_assoc,← tensorHom_def'_assoc,reassoc_of% l,← F.map_comp,a,
    F.map_comp]
  have p := associator_naturality (𝟙 (F.obj A)) (F.map g) (F.map h)
  simp only [id_tensorHom] at p
  rw [reassoc_of% p,r]
  simpa only [assoc] using t A n j =≫ F.map (A ◁ (g ⊗ₘ h))

omit [IsAlgClosed k] [F.Linear k] in
theorem Covers.association (c : Covers X) (t : ∀ A,
    (m A X).hom ▷ F.obj X ≫ (m (A ⊗ X) X).hom ≫ F.map (α_ A X X).hom =
      (α_ _ _ _).hom ≫ F.obj A ◁ (m X X).hom ≫ (m A (X ⊗ X)).hom) (A B T : C) :
    (m A B).hom ▷ F.obj T ≫ (m (A ⊗ B) T).hom ≫ F.map (α_ A B T).hom =
      (α_ _ _ _).hom ≫ F.obj A ◁ (m B T).hom ≫ (m A (B ⊗ T)).hom :=
  association_of_family u (fun _ : Unit => X) (fun i => ⟨(),c i⟩)
    (fun A _ _ => t A) A B T

include e in
private theorem extend_cover (c : Covers X) (h : P.FullPair P) (w : P.FullPair (P.mul P)) :
    ∃ v : curriedTensorPre F ≅ curriedTensorPost F,
      (∀ A, (v.hom.app A).app X = (P.μ e A).hom) ∧
      ∃ _ : F.Monoidal, ∀ A B, Functor.LaxMonoidal.μ F A B = (v.hom.app A).app B := by
  obtain ⟨v,t⟩ := extend e c h
  have a := compatible e c w v t
  have s := c.association v (by
    intro A
    change (v.hom.app A).app X ▷ F.obj X ≫ (v.hom.app _).app X ≫ _ =
      _ ≫ F.obj A ◁ (v.hom.app X).app X ≫ (v.hom.app _).app _
    rw [t,t,t]
    erw [a]
    exact (P.μ_mul e P A).symm)
  let z := coreMonoidalOfAssociativity F e (fun A B => (v.app A).app B) (TensorComparison.natural F v) s
  exact ⟨v,t,z.toMonoidal,fun _ _ => rfl⟩

include e in
/-- A self-dual link determines the tensor structure if its even powers
cover the simple objects and at most one new summand enters at a time. -/
theorem Dual.monoidal_of_even [Simple X] [ExactPairing X X] [ExactPairing X' X']
    (d : P.Dual) (h : ∀ n, Semisimple.OneNew k (tower X (n+2)) (tower X n))
    (n : ℕ) (c : Covers (tower X (n+n))) : Nonempty F.Monoidal := by
  obtain ⟨_,_,z,_⟩ := extend_cover e c (d.full h _) (d.square n (d.full h _))
  exact ⟨z⟩

variable [BraidedCategory C] [BraidedCategory D]
open BraidedCategory

omit [IsAlgClosed k] [F.Linear k] in
theorem Covers.crossing (c : Covers X) (t :
    (m X X).hom ≫ F.map (β_ _ _).hom = (β_ _ _).hom ≫ (m X X).hom) (A B : C) :
    (m A B).hom ≫ F.map (β_ _ _).hom = (β_ _ _).hom ≫ (m B A).hom := by
  apply c.test (F ⋙ tensorRight (F.obj B))
  intro f
  apply c.test (F ⋙ tensorLeft (F.obj X))
  intro g
  change F.obj X ◁ F.map g ≫ F.map f ▷ _ ≫ _ =
    F.obj X ◁ F.map g ≫ F.map f ▷ _ ≫ _
  rw [← tensorHom_def'_assoc,← tensorHom_def'_assoc,← assoc,TensorComparison.natural,assoc,← F.map_comp,
    braiding_naturality,F.map_comp,← assoc,t,assoc,braiding_naturality_assoc,TensorComparison.natural]

include e in
theorem of_cover (c : Covers X) (h : P.FullPair P) (w : P.FullPair (P.mul P))
    (b : P.Cross P) : Nonempty F.Braided := by
  obtain ⟨v,t,z,g⟩ := extend_cover e c h w
  refine ⟨{ z with braided := fun A B => ?_ }⟩
  rw [g,g]
  apply c.crossing v _ A B
  change (v.hom.app X).app X ≫ _ = _ ≫ (v.hom.app X).app X
  rw [t]
  exact Pairs.braiding e b

include e in
/-- A test involving only translations by X, its duality and its self-crossing. -/
theorem recognition [Simple X] [ExactPairing X X] [ExactPairing X' X']
    (d : P.Dual) (b : P.Cross P) (h : ∀ n, Semisimple.OneNew k (tower X (n+2)) (tower X n))
    (n : ℕ) (c : Covers (tower X (n+n))) : Nonempty F.Braided :=
  of_cover e c (d.full h _) (d.square n (d.full h _)) (b.powers _ _)

end CatLib.TensorLink
