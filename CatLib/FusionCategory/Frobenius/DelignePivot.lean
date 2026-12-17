/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:08:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorPivot
public import CatLib.CategoryTheory.Abelian.DeligneHom
public import CatLib.CategoryTheory.Abelian.DelignePresentation
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import CatLib.TensorCategory.Pivotal.PairMultiplicity
public import CatLib.TensorCategory.Pivotal.PivotalGlobalDimension

/-! # Pivotal structures on a fusion Deligne product

Exterior Hom spaces are spanned by elementary arrows. The comparison
on pairs therefore commutes with arbitrary arrows between pairs.
Splitting exterior covers extends it to the entire category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits PivotalTransport
open CategoryTheory.Functor.LaxMonoidal
open scoped TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem extend_comparison {A E : Type*} [Category* E] (J : A → E) (G : E ⥤ E)
    (u : ∀ a, J a ≅ G.obj (J a))
    (nat : ∀ {a b} (f : J a ⟶ J b), f ≫ (u b).hom = (u a).hom ≫ G.map f)
    (cover : ∀ X : E, ∃ a, ∃ q : J a ⟶ X, ∃ i : X ⟶ J a, i ≫ q = 𝟙 X) :
    ∃ e : 𝟭 E ≅ G, ∀ a, e.hom.app (J a) = (u a).hom := by
  choose a q i hi using cover
  let t (X : E) := i X ≫ (u (a X)).hom ≫ G.map (q X)
  have hn {b : A} {X : E} (f : J b ⟶ X) : f ≫ t X = (u b).hom ≫ G.map f := by
    unfold t
    rw [← Category.assoc, ← Category.assoc, nat, Category.assoc, ← G.map_comp,
      Category.assoc, hi, Category.comp_id]
  let s (X : E) : X ≅ G.obj X := {
    hom := t X
    inv := G.map (i X) ≫ (u (a X)).inv ≫ q X
    hom_inv_id := by
      unfold t
      rw [Category.assoc, Category.assoc, ← G.map_comp_assoc, ← Category.assoc (u _).hom,
        ← nat]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, hi, Category.comp_id]
    inv_hom_id := by
      rw [Category.assoc, Category.assoc, hn (q X), Iso.inv_hom_id_assoc, ← G.map_comp,
        hi, G.map_id] }
  have sn {X Y : E} (f : X ⟶ Y) : f ≫ t Y = t X ≫ G.map f := by
    have : Epi (q X) := epi_of_epi_fac (hi X)
    apply (cancel_epi (q X)).mp
    rw [← Category.assoc, hn, ← Category.assoc, hn, G.map_comp, Category.assoc]
  refine ⟨NatIso.ofComponents s (fun f => sn f), fun b => ?_⟩
  change t (J b) = _
  simpa only [Category.id_comp, G.map_id, Category.comp_id] using hn (𝟙 (J b))

universe l v
variable (k : Type l) [Field k] {C D E : Type*}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    (T : DeligneTensorProduct.{v, max (v+1) l} k C D E)
    [T.tensor.obj.Monoidal] (p : PivotalStructure C) (q : PivotalStructure D)

local notation "J" => T.tensor.obj
local notation "u" => exteriorComparison (J) p q

omit [T.tensor.obj.Monoidal] in
private theorem split_cover (X : E) :
    ∃ a, ∃ f : (J).obj a ⟶ X, ∃ i : X ⟶ (J).obj a, i ≫ f = 𝟙 X := by
  obtain ⟨a, f, hf⟩ := T.exists_epi_from_exterior (LocallyFinite.finite_length (k := k) X)
  let : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple k) X
  exact ⟨a, f, Projective.factorThru (𝟙 X) f, Projective.factorThru_comp _ _⟩

private theorem exterior_natural {a b : C × D} (f : (J).obj a ⟶ (J).obj b) :
    f ≫ ((u) b).hom = ((u) a).hom ≫ (doubleDual E).map f := by
  obtain ⟨x, rfl⟩ := (T.homEquiv a.1 b.1 a.2 b.2).surjective f
  induction x using TensorProduct.inductionOn with
  | tmul g h =>
    rw [T.homEquiv_tmul]
    exact exteriorComparison_natural (J) p q (g ×ₘ h)
  | add _ _ ig ih =>
    rw [map_add, Preadditive.add_comp, (doubleDual E).map_add, Preadditive.comp_add, ig, ih]

theorem exists_product_pivotal :
    ∃ r : PivotalStructure E, ∀ a, r.iso.hom.app ((J).obj a) = ((u) a).hom := by
  obtain ⟨e, he⟩ := extend_comparison (J).obj (doubleDual E) (u)
    (fun f => exterior_natural k T p q f) (split_cover k T)
  have pairEq (a b : C × D) :
      e.hom.app ((J).obj a ⊗ (J).obj b) =
      (e.hom.app ((J).obj a) ⊗ₘ e.hom.app ((J).obj b)) ≫
        (doubleDualTensor ((J).obj a) ((J).obj b)).hom := by
    apply (cancel_mono ((doubleDual E).map (μ (J) a b))).mp
    rw [← e.hom.naturality (μ (J) a b), he, he, he, Category.assoc]
    exact exteriorComparison_tensor (J) p q a b
  refine ⟨⟨e, ?_⟩, he⟩
  intro X Y
  obtain ⟨a, f, i, hi⟩ := split_cover k T X
  obtain ⟨b, g, j, hj⟩ := split_cover k T Y
  have : Epi (f ⊗ₘ g) := epi_of_epi_fac (show (i ⊗ₘ j) ≫ (f ⊗ₘ g) = 𝟙 _ by
    rw [tensorHom_comp_tensorHom, hi, hj]; simp)
  apply (cancel_epi (f ⊗ₘ g)).mp
  have nat {X Y : E} (f : X ⟶ Y) : f ≫ e.hom.app Y = e.hom.app X ≫ (doubleDual E).map f :=
    e.hom.naturality f
  rw [nat, pairEq, ← Category.assoc (f ⊗ₘ g), tensorHom_comp_tensorHom, nat, nat,
    ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, doubleDualTensor_natural]

/-- The pivot on the Deligne product induced from the factors. -/
def productPivotal : PivotalStructure E := (exists_product_pivotal k T p q).choose

theorem productPivotal_app (a : C × D) :
    (productPivotal k T p q).iso.hom.app ((J).obj a) = ((u) a).hom :=
  (exists_product_pivotal k T p q).choose_spec a

private theorem paired_trace {A : Type*} [Category* A] [FusionCategory k A]
    (r : PivotalStructure A) (X : A) :
    (paired r X).forward.coevaluation' ≫ (paired r X).backward.evaluation' =
      pivotalDimension k r X • 𝟙 (𝟙_ A) :=
  quantumDimension_asHom k (r.iso.hom.app X)

/-- The induced comparison has exactly the product dimension. -/
theorem pivotalDimension_product (X : C) (Y : D) :
    pivotalDimension k (productPivotal k T p q) ((J).obj (X, Y)) =
      pivotalDimension k p X * pivotalDimension k q Y := by
  change quantumDimension k ((productPivotal k T p q).iso.hom.app ((J).obj (X, Y))) = _
  rw [productPivotal_app]
  let P := pair (paired p X) (paired q Y)
  change quantumDimension k (push (J) P).liftIso.hom = _
  rw [CanonicalAlgebra.pairings_trace, pairingTrace_eq_iff]
  change (ε (J) ≫ (J).map P.forward.coevaluation' ≫
    Functor.OplaxMonoidal.δ (J) (X,Y) P.dual) ≫
    μ (J) (X,Y) P.dual ≫ (J).map P.backward.evaluation' ≫ Functor.OplaxMonoidal.η (J) = _
  rw [Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc, ← Category.assoc ((J).map _),
    ← (J).map_comp]
  have he : P.forward.coevaluation' ≫ P.backward.evaluation' =
      (pivotalDimension k p X • 𝟙 (𝟙_ C)) ×ₘ (pivotalDimension k q Y • 𝟙 (𝟙_ D)) :=
    Prod.ext (paired_trace k p X) (paired_trace k q Y)
  rw [he, ← T.homEquiv_tmul, TensorProduct.smul_tmul_smul, map_smul, T.homEquiv_tmul]
  change ε (J) ≫ (_ • (J).map (𝟙 (𝟙_ (C × D)))) ≫ _ = _
  rw [(J).map_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    Functor.Monoidal.ε_η]

section Enveloping
attribute [local instance] FusionCategory.reverseTensor
variable (S : DeligneTensorProduct.{v, max (v+1) l} k C Cᴹᵒᵖ E) [S.tensor.obj.Monoidal]

/-- The product pivot associated to a single pivot on a fusion category. -/
def delignePivotal (p : PivotalStructure C) : PivotalStructure E :=
  productPivotal k S p (reversePivotal p)

variable [IsAlgClosed k]

theorem delignePivotal_left (p : PivotalStructure C) (X : C) :
    pivotalDimension k (delignePivotal k S p) (S.tensor.obj.obj (X, 𝟙_ Cᴹᵒᵖ)) =
      pivotalDimension k p X := by
  rw [delignePivotal, pivotalDimension_product, pivotalDimension_unit_over, mul_one]

theorem delignePivotal_right (p : PivotalStructure C) (hs : p.IsSpherical) (Y : C) :
    pivotalDimension k (delignePivotal k S p) (S.tensor.obj.obj (𝟙_ C, mop Y)) =
      pivotalDimension k p Y := by
  rw [delignePivotal, pivotalDimension_product, pivotalDimension_unit_over, one_mul,
    pivotalDimension_reverse_of_spherical k p hs]

end Enveloping

end CatLib.Frobenius
