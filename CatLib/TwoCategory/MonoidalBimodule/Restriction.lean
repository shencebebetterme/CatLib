/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R4638.
-/
module

public import CatLib.TwoCategory.MonoidalBimodule.Sections
public import CatLib.CategoryTheory.Linear.BraidedFunctorClasses
public import CatLib.CategoryTheory.Abelian.DeligneProduct.ProductFunctor
public import CatLib.TensorCategory.Center.RexDeligne

/-! # Restricting a braided tensor functor on a Deligne product

The source and target of restriction are groupoids. The target consists
of pairs with centralizing images. The construction permits arbitrary
braided targets, with the Drinfeld center as the application.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.MonoidalBimodule
open CategoryTheory Limits MonoidalCategory TensorCategory
set_option backward.isDefEq.respectTransparency false

section Groupoids
variable (k : Type*) [Field k] (C D Z : Type*) [Category* C] [Category* D] [Category* Z]
  [Preadditive C] [Preadditive D] [Preadditive Z] [Linear k C] [Linear k D] [Linear k Z]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory Z]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory Z]

/-- Right exact linear braided tensor functors. -/
def Rex := {F : LinearBraidedFunctor k C Z // PreservesFiniteColimits F.toFunctor}

variable {k C D Z}

abbrev Rex.functor (F : Rex k C Z) := F.val.toFunctor

instance (F : Rex k C Z) : F.functor.Braided := F.val.braided

theorem Rex.rightExact (F : Rex k C Z) : IsRightExactLinear k F.functor :=
  ⟨F.val.additive, F.val.linear, F.property⟩

def Rex.of (F : C ⥤ Z) [F.Braided] (h : IsRightExactLinear k F) : Rex k C Z :=
  ⟨{ toFunctor := F, additive := h.1, linear := h.2.1, braided := inferInstance }, h.2.2⟩

instance : Groupoid (Rex k C Z) where
  Hom F G := { i : F.functor ≅ G.functor // i.hom.IsMonoidal }
  id _ := ⟨Iso.refl _, by dsimp; infer_instance⟩
  comp := fun ⟨a, _⟩ ⟨b, _⟩ => ⟨a ≪≫ b, by dsimp; infer_instance⟩
  inv := fun ⟨a, _⟩ => ⟨a.symm, by dsimp; infer_instance⟩
  id_comp _ := Subtype.ext (Iso.refl_trans _)
  comp_id _ := Subtype.ext (Iso.trans_refl _)
  assoc _ _ _ := Subtype.ext (Iso.trans_assoc _ _ _)
  inv_comp _ := Subtype.ext (Iso.symm_self_id _)
  comp_inv _ := Subtype.ext (Iso.self_symm_id _)

variable (k C D Z)

/-- Restriction remembers exactly the two braided functors with
mutually centralizing images. -/
structure Pair where
  left : Rex k C Z
  right : Rex k D Z
  central : ∀ X Y, Centralizes (left.functor.obj X) (right.functor.obj Y)

instance : Groupoid (Pair k C D Z) :=
  inferInstanceAs (Groupoid (InducedCategory (Rex k C Z × Rex k D Z)
    (fun p : Pair k C D Z => (p.left, p.right))))

end Groupoids

attribute [local instance] productBraiding

universe v
variable {k : Type*} [Field k] {C D E Z : Type (v+1)}
  [Category.{v} C] [Category.{v} D] [Category.{v} E] [Category.{v} Z]
  [Preadditive C] [Preadditive D] [Preadditive E] [Preadditive Z]
  [Linear k C] [Linear k D] [Linear k E] [Linear k Z]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory Z]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory E] [BraidedCategory Z]
  {K : C × D ⥤ E} [K.Braided]

omit [Preadditive C] [Preadditive D] [Preadditive E] [Preadditive Z] in
theorem isProdBraided_comp (F : E ⥤ Z) [F.Braided] : IsProdBraided (K ⋙ F) :=
  fun x x' y y' => Functor.LaxBraided.braided (F := K ⋙ F) (x,y) (x',y')

def restrictPair (h : IsDeligneTensorProduct k (Functor.curry.obj K)) (F : Rex k E Z) :
    Pair k C D Z where
  left := Rex.of (Prod.sectL C (𝟙_ D) ⋙ K ⋙ F.functor)
    ((h.isRightExactBilinear.2 _).comp F.rightExact)
  right := Rex.of (Prod.sectR (𝟙_ C) D ⋙ K ⋙ F.functor)
    ((h.isRightExactBilinear.1 _).comp F.rightExact)
  central := PrTensorLemmas.centralize_sectL_sectR (isProdBraided_comp (K := K) F.functor)

/-- Restrict a tensor functor to the two unit sections. -/
def restriction (h : IsDeligneTensorProduct k (Functor.curry.obj K)) :
    Rex k E Z ⥤ Pair k C D Z where
  obj := restrictPair h
  map {F G} i := by
    have hi := i.property
    refine ⟨⟨⟨Functor.isoWhiskerLeft (Prod.sectL C (𝟙_ D)) (Functor.isoWhiskerLeft K i.val), ?_⟩,
      ⟨Functor.isoWhiskerLeft (Prod.sectR (𝟙_ C) D) (Functor.isoWhiskerLeft K i.val), ?_⟩⟩⟩
    all_goals simp only [Functor.isoWhiskerLeft_hom]; infer_instance
  map_id _ := rfl
  map_comp _ _ := rfl

open Functor.LaxMonoidal

/-- The componentwise tensor product functor. Its tensorator uses the
braiding of the right image past the left image. -/
abbrev Pair.tensor (p : Pair k C D Z) : C × D ⥤ Z :=
  p.left.functor.prod p.right.functor ⋙ MonoidalCategory.tensor Z

theorem Pair.μ_tensor (p : Pair k C D Z) (x x' : C) (y y' : D) :
    μ p.tensor (x,y) (x',y') = tensorμ (p.left.functor.obj x) (p.right.functor.obj y)
      (p.left.functor.obj x') (p.right.functor.obj y') ≫
      (μ p.left.functor x x' ⊗ₘ μ p.right.functor y y') := rfl

theorem Pair.isProdBraided (p : Pair k C D Z) : IsProdBraided p.tensor :=
  isProdBraided_prod_comp_tensor _ _ p.central

theorem Pair.bilinear (p : Pair k C D Z) (hz : IsRightExactBilinear k (curriedTensor Z)) :
    IsRightExactBilinear k (Functor.curry.obj p.tensor) := by
  refine ⟨fun x => IsRightExactLinear.of_iso
    (F := p.right.functor ⋙ tensorLeft (p.left.functor.obj x))
    (NatIso.ofComponents (fun _ => Iso.refl _) fun g => ?_) (p.right.rightExact.comp (hz.1 _)),
    fun y => IsRightExactLinear.of_iso
    (F := p.left.functor ⋙ tensorRight (p.right.functor.obj y))
    (NatIso.ofComponents (fun _ => Iso.refl _) fun f => ?_) (p.left.rightExact.comp (hz.2 _))⟩
  · change p.left.functor.obj x ◁ p.right.functor.map g ≫ 𝟙 _ =
      𝟙 _ ≫ (p.left.functor.map (𝟙 x) ⊗ₘ p.right.functor.map g)
    simp
  · change p.left.functor.map f ▷ p.right.functor.obj y ≫ 𝟙 _ =
      𝟙 _ ≫ (p.left.functor.map f ⊗ₘ p.right.functor.map (𝟙 y))
    simp

theorem Pair.exists_iso (h : IsDeligneTensorProduct k (Functor.curry.obj K))
    {p : Pair k C D Z} {F : Rex k E Z} (i : K ⋙ F.functor ≅ p.tensor)
    (hi : i.hom.IsMonoidal) : Nonempty (restrictPair h F ≅ p) := by
  obtain ⟨⟨t,ht⟩,⟨s,hs⟩⟩ := exists_section_isos (T := p.left.functor)
    (S := p.right.functor) i hi
  let a : restrictPair h F ⟶ p := ⟨⟨⟨t,ht⟩,⟨s,hs⟩⟩⟩
  exact ⟨asIso a⟩

variable [AdmitsFiniteAbelian k C] [AdmitsFiniteAbelian k D]

/-- A monoidal isomorphism on all exterior pairs extends uniquely. -/
theorem existsUnique_hom (h : IsDeligneTensorProduct k (Functor.curry.obj K))
    (r : IsRexFull k K Z) (hz : IsRightExactBilinear k (curriedTensor Z))
    {F G : Rex k E Z} (i : K ⋙ F.functor ≅ K ⋙ G.functor) (hi : i.hom.IsMonoidal) :
    ∃! a : F ⟶ G, Functor.isoWhiskerLeft K a.val = i := by
  have d := h.isRexDense_curry
  obtain ⟨j, hj, u⟩ := d.existsUnique_iso r F.rightExact G.rightExact i
  exact ⟨⟨j, d.isMonoidal_of_whiskerLeft hz F.rightExact j (hj.symm ▸ hi)⟩,
    hj, fun a ha => Subtype.ext (u _ ha)⟩

theorem existsUnique_restrict (h : IsDeligneTensorProduct k (Functor.curry.obj K))
    (r : IsRexFull k K Z) (hz : IsRightExactBilinear k (curriedTensor Z))
    {F G : Rex k E Z} (b : restrictPair h F ⟶ restrictPair h G) :
    ∃! a : F ⟶ G, (restriction h).map a = b := by
  obtain ⟨i, hi, l, s⟩ := exists_natIso_of_sections
    (isProdBraided_comp (K := K) F.functor) (isProdBraided_comp (K := K) G.functor)
    b.hom.1.val b.hom.1.property b.hom.2.val b.hom.2.property
  obtain ⟨a, ha, u⟩ := existsUnique_hom h r hz (F := F) (G := G) i hi
  refine ⟨a, ?_, fun a' ha' => u a' ?_⟩
  · subst i
    exact InducedCategory.hom_ext (Prod.ext (Subtype.ext (Iso.ext (NatTrans.ext (funext l))))
      (Subtype.ext (Iso.ext (NatTrans.ext (funext s)))))
  · subst b
    have := a'.property
    apply Iso.ext
    rw [Functor.isoWhiskerLeft_hom]
    exact natTrans_ext_of_sections (fun x => (l x).symm) (fun y => (s y).symm)

/-- Restriction is fully faithful whenever precomposition is full on
right exact linear functors to the target. -/
def fullyFaithful (h : IsDeligneTensorProduct k (Functor.curry.obj K))
    (r : IsRexFull k K Z) (hz : IsRightExactBilinear k (curriedTensor Z)) :
    (restriction (Z := Z) h).FullyFaithful where
  preimage b := (existsUnique_restrict h r hz b).choose
  map_preimage b := (existsUnique_restrict h r hz b).choose_spec.1
  preimage_map a := ((existsUnique_restrict h r hz ((restriction h).map a)).choose_spec.2 a rfl).symm

end CatLib.TwoCategory.MonoidalBimodule
