/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.Center
public import CatLib.FusionCategory.ModularExtension.Relative.Torsor
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Torsor.Basic

/-! # The relative product group and its action on marked extensions -/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory.MinimalExtension
open CategoryTheory MonoidalCategory CatLib.FusionCategory
set_option backward.isDefEq.respectTransparency false

universe v w u u₀ u₁ u₂ u₃ u₄

variable {E : Type w} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [AdmitsFusion ℂ E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [AdmitsFusion ℂ C]

local notation "I" => MugerCenterEmbedding.id ℂ E

/-- Changing the second marking along a monoidal isomorphism preserves the
relative product, by the functoriality of free local modules. -/
theorem _root_.CatLib.FusionCategory.IsRelativeProduct.of_iso
    {E : Type u₀} [Category.{v} E] [Preadditive E] [Linear ℂ E]
    [MonoidalCategory E] [SymmetricCategory E]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C]
    {D : Type u₄} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
    [BraidedCategory D]
    {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M]
    {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
    [BraidedCategory N]
    {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
    [BraidedCategory Z]
    {η : E ⥤ C} [η.Braided] {θ : E ⥤ D} [θ.Braided] {ι : C ⥤ M} [ι.Braided] {κ : D ⥤ N}
    [κ.Braided] {j : C ⥤ Z} [j.Braided] {l l' : D ⥤ Z} [l.Braided] [l'.Braided]
    (h : IsRelativeProduct η θ ι κ j l) (e : l ≅ l') [NatTrans.IsMonoidal e.hom] :
    IsRelativeProduct η θ ι κ j l' := by
  obtain ⟨hη, hθ, hι, hκ, P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, A, _, _, hA, hg,
    H, _, h1, h2, h3, h4, h5⟩ := h
  let _ := Functor.constUnitMonoidalB D (D := M)
  refine ⟨hη, hθ, hι, hκ, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, T, ‹_›,
    hT, hb, A, ‹_›, ‹_›, hA, hg, H, ‹_›, h1, h2, h3, h4, ?_⟩
  obtain ⟨u, _, hu⟩ := h5
  exact ⟨u ≫ Functor.whiskerRight e.hom (H ⋙ LocalModules.forget A), inferInstance,
    fun d => RelativeProduct.isIso_comp_hom_act (hu d) (H.map (e.hom.app d))⟩

/-- A marked relative product computes the equivalence on extension classes. -/
theorem productEquiv_cls {s : MugerCenterEmbedding ℂ E C}
    {X Y : MinimalExtension C} {G : MinimalExtension E}
    (r : IsRelativeProduct s.F (𝟭 E) X.ι G.ι Y.ι (s.F ⋙ Y.ι)) :
    productEquiv s X.cls G.cls = Y.cls :=
  (productEquiv_apply_iff _ _ _ _).mpr ⟨X, Y, G, rfl, rfl, rfl, r⟩

/-- A product with one factor the symmetric center is preserved by an equivalence
of the output extensions over the base. -/
theorem _root_.CatLib.FusionCategory.IsRelativeProduct.of_over {s : MugerCenterEmbedding ℂ E C}
    {X Y Z : MinimalExtension C} {G : MinimalExtension E}
    (h : IsRelativeProduct s.F (𝟭 E) X.ι G.ι Y.ι (s.F ⋙ Y.ι))
    (e : LinearBraidedEquivalence.Over ℂ Y.ι Z.ι) :
    IsRelativeProduct s.F (𝟭 E) X.ι G.ι Z.ι (s.F ⋙ Z.ι) := by
  have := s.ff.full
  have := s.ff.faithful
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := E)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := E)
  let _ := AdmitsMultitensor.rigidCategory ℂ E
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, T, _, _, _, hd, he⟩ :=
    h.exists_isEquivalentExtension_glue
  exact isRelativeProduct_of_isEquivalentExtension_glue s.isBraidedFusionOver
    X.isMinimalExtension G.isMinimalExtension T hd (he.trans e)

/-- The class equation detects the relative product on the given representatives. -/
theorem productEquiv_cls_iff (s : MugerCenterEmbedding ℂ E C)
    (X : MinimalExtension C) (G : MinimalExtension E) (Y : MinimalExtension C) :
    productEquiv s X.cls G.cls = Y.cls ↔ IsRelativeProduct s.F (𝟭 E) X.ι G.ι Y.ι (s.F ⋙ Y.ι) := by
  refine ⟨fun h => ?_, fun r => productEquiv_cls (s := s) (X := X) (G := G) (Y := Y) r⟩
  obtain ⟨Z, r⟩ := exists_isRelativeProduct s X G
  have e : Z.cls = Y.cls := (productEquiv_cls (s := s) (X := X) (G := G) (Y := Z) r).symm.trans h
  exact IsRelativeProduct.of_over (s := s) (X := X) (G := G) (Y := Z) (Z := Y) r
    (MinimalMext.mk_eq_iff.mp e)

/-- Symmetry of the relative product over the entire base. -/
theorem productEquiv_comm (x y : MinimalMext E) :
    productEquiv I x y = productEquiv I y x := by
  induction x using Quotient.ind with | _ M => ?_
  induction y using Quotient.ind with | _ N => ?_
  obtain ⟨P, h⟩ := exists_isRelativeProduct I M N
  have hp : IsRelativeProduct (𝟭 E) (𝟭 E) M.ι N.ι P.ι (𝟭 E ⋙ P.ι) := h
  refine (productEquiv_cls h).trans ?_
  symm
  apply (productEquiv_apply_iff I _ _ _).mpr
  refine ⟨N, P, M, rfl, rfl, rfl, ?_⟩
  obtain ⟨F, _, _, _, _, _, _, _, a, _, b, _, z, _, t⟩ := hp.exists_isCentralTriple
  have un (G : E ⥤ F) [G.LaxMonoidal] : Functor.MonoidallyIso (𝟭 E ⋙ G) G :=
    ⟨G.leftUnitor, inferInstance⟩
  have e := (un _).symm.trans t.monoidallyIso_right
  exact IsRelativeProduct.of_isCentralTriple (η := 𝟭 E) (mugerCenter_eq_essImage_id E)
    N.isMinimalExtension M.isMinimalExtension P.isMinimalExtension (a := b) (b := a) (z := z)
    ⟨t.isCentralEmbedding_right, t.isCentralEmbedding_left, t.isCentralEmbedding_rev,
      fun _ _ => (t.centralize_left_right _ _).symm, t.centralize_right_rev, t.centralize_left_rev,
      e.symm.trans t.monoidallyIso_rev, (un _).trans e.symm, t.FPdimCat_eq⟩

/-- Multiplying successively by two symmetric extensions agrees with
multiplying once by their relative product. -/
theorem productEquiv_assoc (s : MugerCenterEmbedding ℂ E C) (x : MinimalMext C)
    (g h : MinimalMext E) :
    productEquiv s (productEquiv s x g) h = productEquiv s x (productEquiv I g h) := by
  induction x using Quotient.ind with | _ M => ?_
  induction g using Quotient.ind with | _ N => ?_
  induction h using Quotient.ind with | _ L => ?_
  obtain ⟨Y, r₁⟩ := exists_isRelativeProduct s M N
  obtain ⟨Z, r₂⟩ := exists_isRelativeProduct s Y L
  obtain ⟨K, r₃⟩ := exists_isRelativeProduct I N L
  obtain ⟨Z', r₄⟩ := exists_isRelativeProduct s M K
  change productEquiv s (productEquiv s M.cls N.cls) L.cls =
    productEquiv s M.cls (productEquiv I N.cls L.cls)
  rw [productEquiv_cls r₁, productEquiv_cls r₂, productEquiv_cls r₃, productEquiv_cls r₄]
  obtain ⟨r⟩ := AdmitsMultitensor.hasDuals (k := ℂ) (C := E)
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := E)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := E)
  exact MinimalMext.mk_eq_iff.mpr (RelativeProduct.isEquivalentExtension_assoc r₁ r₂ r₃ r₄)

/-- The relative product gives the group law. The identity is the unique
quotient of a fixed extension by itself, here taken from the center. -/
instance : CommGroup (MinimalMext E) := by
  let := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := E)
  let := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := E)
  let a := (isMinimalExtension_ofBraided E).exists_minimalExtension_isEquivalentExtension.choose.cls
  let u := (productEquiv I a).symm a
  have one (x : MinimalMext E) : productEquiv I u x = x := by
    obtain ⟨b,rfl⟩ := (productEquiv I a).surjective x
    rw [← productEquiv_assoc, productEquiv_comm u, Equiv.apply_symm_apply]
  let _ : Mul (MinimalMext E) := ⟨fun x y => productEquiv I x y⟩
  let _ : One (MinimalMext E) := ⟨u⟩
  let _ : Inv (MinimalMext E) := ⟨fun x => (productEquiv I x).symm u⟩
  let _ : Group (MinimalMext E) := Group.ofLeftAxioms (productEquiv_assoc I) one fun x =>
    (productEquiv_comm _ x).trans ((productEquiv I x).apply_symm_apply u)
  exact { mul_comm := productEquiv_comm }

/-- The two output markings of a relative product over the entire base
may both be taken to be the marking of the resulting extension. -/
theorem exists_product (M N : MinimalExtension E) :
    ∃ P : MinimalExtension E, IsRelativeProduct (𝟭 E) (𝟭 E) M.ι N.ι P.ι P.ι := by
  obtain ⟨P, h⟩ := exists_isRelativeProduct I M N
  exact ⟨P, h.of_iso P.ι.leftUnitor⟩

/-- Any relative product represents the product of the marked classes. -/
theorem mul_eq_of_isRelativeProduct {M N P : MinimalExtension E}
    (h : IsRelativeProduct (𝟭 E) (𝟭 E) M.ι N.ι P.ι P.ι) :
    M.cls * N.cls = P.cls := by
  have : NatTrans.IsMonoidal P.ι.leftUnitor.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal P.ι.leftUnitor.inv)
  exact productEquiv_cls (s := I) (X := M) (G := N) (Y := P)
    (h.of_iso P.ι.leftUnitor.symm)

/-- The group operation uses the identity marking of the whole symmetric category. -/
theorem productEquiv_id (g h : MinimalMext E) : productEquiv I g h = g * h := rfl

variable (s : MugerCenterEmbedding ℂ E C)

theorem productEquiv_mul (x : MinimalMext C) (g h : MinimalMext E) :
    productEquiv s x (g * h) = productEquiv s (productEquiv s x h) g := by
  rw [mul_comm, ← productEquiv_id, productEquiv_assoc]

@[simp] theorem productEquiv_one (x : MinimalMext C) : productEquiv s x 1 = x := by
  obtain ⟨g, hg⟩ := (productEquiv s x).surjective x
  exact (congrArg (fun y => productEquiv s y 1) hg.symm).trans (by
    rw [← productEquiv_mul, one_mul, hg])

/-- A marking of the Müger center determines a left action of its extension
group. Different markings may act differently, so the marking is explicit. -/
@[instance_reducible] def relativeAction : MulAction (MinimalMext E) (MinimalMext C) where
  smul g x := productEquiv s x g
  one_smul := productEquiv_one s
  mul_smul g h x := productEquiv_mul s x g h

/-- The group action computes exactly the marked relative product relation. -/
theorem smul_eq_iff (g : MinimalMext E) (x y : MinimalMext C) :
    letI := relativeAction s
    g • x = y ↔ productRel s x g y :=
  productEquiv_apply_iff s x g y

/-- In particular, an actual relative product gives the translate on classes. -/
theorem smul_eq_of_isRelativeProduct {M P : MinimalExtension C} {N : MinimalExtension E}
    (h : IsRelativeProduct s.F (𝟭 E) M.ι N.ι P.ι (s.F ⋙ P.ι)) :
    letI := relativeAction s
    N.cls • M.cls = P.cls :=
  productEquiv_cls h

/-- Relative division is the unique group element carrying one class to another. -/
theorem existsUnique_smul_eq (x y : MinimalMext C) :
    letI := relativeAction s
    ∃! g : MinimalMext E, g • x = y := by
  let := relativeAction s
  exact ⟨(productEquiv s x).symm y, (productEquiv s x).apply_symm_apply y,
    fun g hg => (productEquiv s x).injective (hg.trans ((productEquiv s x).apply_symm_apply y).symm)⟩

/-- When an extension exists the marked classes form a torsor. Translation
uses the relative product, and subtraction uses its inverse equivalence. -/
@[instance_reducible] def relativeTorsor (h : Nonempty (MinimalExtension C)) :
    AddTorsor (Additive (MinimalMext E)) (MinimalMext C) where
  nonempty := h.map cls
  vadd g x := productEquiv s x g.toMul
  zero_vadd := productEquiv_one s
  add_vadd g h x := productEquiv_mul s x g.toMul h.toMul
  vsub y x := Additive.ofMul ((productEquiv s x).symm y)
  vsub_vadd' y x := (productEquiv s x).apply_symm_apply y
  vadd_vsub' g x := congrArg Additive.ofMul ((productEquiv s x).symm_apply_apply g.toMul)

end CatLib.TensorCategory.MinimalExtension
