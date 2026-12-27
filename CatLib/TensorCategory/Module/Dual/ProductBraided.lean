/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R4638.
-/
module

public import CatLib.TensorCategory.Module.Dual.ProductMonoidal
public import CatLib.CategoryTheory.Abelian.DeligneExistence
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
public import CatLib.CategoryTheory.Monoidal.BraidedProduct
public import CatLib.TensorCategory.ProdBraided

/-! # Braiding a finite Deligne tensor product without rigidity

Transport the two hexagons using the relative center of a tensor functor,
then use epimorphic covers by exterior products to test them in the target.
-/
@[expose] public section
noncomputable section

namespace CatLib.TensorCategory
open CategoryTheory MonoidalCategory RelativeHalfBraiding
open Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

universe w v u v₁ u₁

section Dense

variable {k : Type w} [Field k] {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  [BraidedCategory X] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] {U : X ⥤ E} [U.Monoidal]

/-- Let `U : X ⥤ E` be a monoidal functor that is dense for right exact functors, where the tensor
product of `E` is right exact and linear in each variable. A braiding of `X` extends to a braiding
of `E`. -/
theorem exists_braidedCategory_of_isRexDense (hU : IsRexDense k U)
    (hL : ∃ a : Abelian E, a.toPreadditive = ‹Preadditive E›)
    (hE : IsRightExactBilinear k (curriedTensor E)) :
    ∃ _ : BraidedCategory E, ∀ x y : X,
      μ U x y ≫ U.map (β_ x y).hom = (β_ (U.obj x) (U.obj y)).hom ≫ μ U y x := by
  obtain ⟨φ, hφ⟩ := hU.exists_natIso₂ hU hL (F := curriedTensor E) (G := (curriedTensor E).flip)
    hE ⟨hE.2, hE.1⟩ (fun x y => mapCrossing U (β_ x y))
    (fun {x x'} f y => ((RelativeCenter.push U).map ((Center.ofBraided X).map f)).comm y)
    (fun x _ _ g => (ofTensorFunctor U (Center.ofBraidedObj x)).naturality g)
  let c (p q : E) : p ⊗ q ⟶ q ⊗ p := (φ.hom.app p).app q
  have hc (x y : X) : c (U.obj x) (U.obj y) =
      (mapCrossing U (β_ x y)).hom := hφ x y
  have hl {p p' : E} (f : p ⟶ p') (q : E) : f ▷ q ≫ c p' q = c p q ≫ q ◁ f :=
    congrArg (fun t => NatTrans.app t q) (φ.hom.naturality f)
  have hr (p : E) {q q' : E} (g : q ⟶ q') : p ◁ g ≫ c p q' = c p q ≫ g ▷ p :=
    (φ.hom.app p).naturality g
  have hepi {p p' q q' : E} (f : p ⟶ p') (g : q ⟶ q') [Epi f] [Epi g] : Epi (f ⊗ₘ g) := by
    have := (hE.1 p').preservesEpimorphisms
    have := (hE.2 q).preservesEpimorphisms
    have h₁ : Epi (f ▷ q) := ((curriedTensor E).flip.obj q).map_epi f
    have h₂ : Epi (p' ◁ g) := ((curriedTensor E).obj p').map_epi g
    rw [tensorHom_def]
    exact epi_comp _ _
  have hn {p p' q q' : E} (f : p ⟶ p') (g : q ⟶ q') : (f ⊗ₘ g) ≫ c p' q' = c p q ≫ (g ⊗ₘ f) := by
    rw [tensorHom_def, tensorHom_def', Category.assoc, hr, reassoc_of% (hl f q)]
  let b : BraidedCategory E :=
    { braiding := fun p q => (φ.app p).app q
      braiding_naturality_right := fun p _ _ g => hr p g
      braiding_naturality_left := fun f q => hl f q
      hexagon_forward := fun p q r => by
        change (α_ p q r).hom ≫ c p (q ⊗ r) ≫ (α_ q r p).hom =
          c p q ▷ r ≫ (α_ q p r).hom ≫ q ◁ c p r
        obtain ⟨x, f, hf⟩ := hU.1 p
        obtain ⟨y, g, hg⟩ := hU.1 q
        obtain ⟨z, t, ht⟩ := hU.1 r
        have := hepi f g
        have := hepi (f ⊗ₘ g) t
        have h₁ : (α_ (U.obj x) (U.obj y) (U.obj z)).hom ≫ c (U.obj x) (U.obj y ⊗ U.obj z) ≫
            (α_ (U.obj y) (U.obj z) (U.obj x)).hom = c (U.obj x) (U.obj y) ▷ U.obj z ≫
              (α_ (U.obj y) (U.obj x) (U.obj z)).hom ≫ U.obj y ◁ c (U.obj x) (U.obj z) := by
          have h₂ := mapCrossTests U (β_ x y) (β_ x z)
          have hx : β_ x (y ⊗ z) = crossTests (β_ x y) (β_ x z) :=
            Iso.ext (BraidedCategory.braiding_tensor_right_hom x y z)
          rw [← hx, ← hc, hr, cancel_mono] at h₂
          rw [h₂]
          simp only [crossTests, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom, ← hc, Category.assoc, Iso.hom_inv_id_assoc,
            Iso.inv_hom_id, Category.comp_id]
        rw [← cancel_epi ((f ⊗ₘ g) ⊗ₘ t), associator_naturality_assoc, reassoc_of% (hn f (g ⊗ₘ t)),
          associator_naturality, reassoc_of% h₁, tensorHom_comp_whiskerRight_assoc, hn f g,
          ← whiskerRight_comp_tensorHom_assoc, associator_naturality_assoc,
          tensorHom_comp_whiskerLeft, hn f t, ← whiskerLeft_comp_tensorHom]
      hexagon_reverse := fun p q r => by
        change (α_ p q r).inv ≫ c (p ⊗ q) r ≫ (α_ r p q).inv =
          p ◁ c q r ≫ (α_ p r q).inv ≫ c p r ▷ q
        obtain ⟨x, f, hf⟩ := hU.1 p
        obtain ⟨y, g, hg⟩ := hU.1 q
        obtain ⟨z, t, ht⟩ := hU.1 r
        have := hepi g t
        have := hepi f (g ⊗ₘ t)
        have h₁ : (α_ (U.obj x) (U.obj y) (U.obj z)).inv ≫ c (U.obj x ⊗ U.obj y) (U.obj z) ≫
            (α_ (U.obj z) (U.obj x) (U.obj y)).inv = U.obj x ◁ c (U.obj y) (U.obj z) ≫
              (α_ (U.obj x) (U.obj z) (U.obj y)).inv ≫ c (U.obj x) (U.obj z) ▷ U.obj y := by
          have h₂ := mapCrossProduct U (β_ x z) (β_ y z)
          have hx : β_ (x ⊗ y) z = crossProduct (β_ x z) (β_ y z) :=
            Iso.ext (BraidedCategory.braiding_tensor_left_hom x y z)
          rw [← hx, ← hc, hl, cancel_mono] at h₂
          rw [h₂]
          simp only [crossProduct, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom, ← hc, Category.assoc, Iso.inv_hom_id_assoc,
            Iso.hom_inv_id, Category.comp_id]
        rw [← cancel_epi (f ⊗ₘ (g ⊗ₘ t)), associator_inv_naturality_assoc,
          reassoc_of% (hn (f ⊗ₘ g) t), associator_inv_naturality, reassoc_of% h₁,
          tensorHom_comp_whiskerLeft_assoc, hn g t, ← whiskerLeft_comp_tensorHom_assoc,
          associator_inv_naturality_assoc, tensorHom_comp_whiskerRight, hn f t,
          ← whiskerRight_comp_tensorHom] }
  refine ⟨b, fun x y => ?_⟩
  change _ = c (U.obj x) (U.obj y) ≫ μ U y x
  rw [hc, mapCrossing_hom, Category.assoc, Category.assoc, Functor.Monoidal.δ_μ,
    Category.comp_id]

end Dense

section Product

variable (k : Type w) [Field k]
  (A : Type (v + 1)) [Category.{v} A] [Preadditive A] [Linear k A] [AdmitsFiniteAbelian k A]
  [MonoidalCategory A] [BraidedCategory A]
  (B : Type (v + 1)) [Category.{v} B] [Preadditive B] [Linear k B] [AdmitsFiniteAbelian k B]
  [MonoidalCategory B] [BraidedCategory B]

/-- Two finite braided monoidal categories `A` and `B`, with tensor products that are right exact
and linear in each variable, have a Deligne product `(a, b) ↦ a ⊠ b` with the componentwise tensor
product and braiding. It is again a finite braided monoidal category of this kind. -/
theorem exists_braidedProduct (hA : IsRightExactBilinear k (curriedTensor A))
    (hB : IsRightExactBilinear k (curriedTensor B)) :
    ∃ (E : Type (v + 1)) (_ : Category.{v} E) (_ : Preadditive E) (_ : Linear k E)
      (_ : MonoidalCategory E) (_ : BraidedCategory E) (K : A × B ⥤ E) (_ : K.Monoidal),
      AdmitsFiniteAbelian k E ∧ IsRightExactBilinear k (curriedTensor E) ∧
        IsDeligneTensorProduct k (Functor.curry.obj K) ∧ IsProdBraided K := by
  obtain ⟨E, _, _, _, T, hf, hT⟩ := AdmitsFiniteAbelian.exists_isDeligneTensorProduct k A B
  obtain ⟨_, _, hE⟩ := hT.exists_monoidalCategory hA hB
  let _ : BraidedCategory (A × B) := productBraiding A B
  obtain ⟨b, hb⟩ := exists_braidedCategory_of_isRexDense hT.isRexDense hT.abelian hE
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, b, Functor.uncurry.obj T,
    inferInstance, hf, hE, by rwa [Functor.curry_obj_uncurry_obj],
    fun x x' y y' => hb (x, y) (x', y')⟩

end Product

end CatLib.TensorCategory
