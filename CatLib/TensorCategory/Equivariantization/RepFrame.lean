/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:29:33 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Translation
public import CatLib.CategoryTheory.Monoidal.SumOfUnits
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-! # The canonical central representation functor of an equivariantization

The canonical functor `Repₖ(G) ⥤ Z(Dᴳ)` sends `V` to `V ⊗ 𝟙_D` with its given
`G`-action. To express this independently of the implementation of copowers,
we use a linear family of columns `ι(v) : 𝟙_D ⟶ K(V)` and dual projections.
They specify the maps on arrows, group action, tensorator and central crossing.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] {D : Type*} [Category* D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] [CategoricalGroupAction G D] [MonoidalGroupAction G D]

local notation "E" => EquivariantObject G D

/-- Coordinates for the central functor `V ↦ V ⊗ 𝟙_D`. The resolution and
pairing state that the columns of any basis give a biproduct of units. -/
structure RepFrame (K : FDRep k G ⥤ Center (EquivariantObject G D)) [K.Monoidal] where
  /-- Insertion of a vector of `V` into its copower. -/
  ι (V : FDRep k G) : V →ₗ[k] (𝟙_ D ⟶ (K.obj V).1.obj)
  /-- Projection by a linear form on `V`. -/
  π (V : FDRep k G) : (V →ₗ[k] k) → ((K.obj V).1.obj ⟶ 𝟙_ D)
  /-- Evaluation `π(ℓ) ∘ ι(v) = ℓ(v) id`. -/
  pair (V : FDRep k G) (v : V) (l : V →ₗ[k] k) : ι V v ≫ π V l = l v • 𝟙 _
  /-- The coordinate decomposition `∑ᵢ ι(bᵢ) π(bᵢ*) = 1`. -/
  total (V : FDRep k G) {n : ℕ} (b : Module.Basis (Fin n) k V) :
    ∑ i, π V (b.coord i) ≫ ι V (b i) = 𝟙 _
  /-- The equivariant object carries the given representation. -/
  action (V : FDRep k G) (g : G) (v : V) :
    translate g (𝟙_ (E)) (K.obj V).1 (ι V v) = ι V (V.ρ g v)
  /-- On arrows `ι(v) ≫ K(f) = ι(f(v))`. -/
  naturality {V W : FDRep k G} (f : V ⟶ W) (v : V) :
    ι V v ≫ (K.map f).f.hom = ι W (f.hom.hom.hom v)
  /-- The unit column gives the tensor unit comparison. -/
  unit : ι (𝟙_ (FDRep k G)) (1 : k) = (ε K).f.hom
  /-- The tensorator takes the tensor product of columns to the column of a pure tensor. -/
  tensor (V W : FDRep k G) (v : V) (w : W) :
    (λ_ (𝟙_ D)).inv ≫ (ι V v ⊗ₘ ι W w) ≫ (μ K V W).f.hom =
      ι (V ⊗ W) (v ⊗ₜ[k] w)
  /-- The half-braiding moves each column past `X` by the unitors. -/
  central (V : FDRep k G) (v : V) (X : E) :
    ι V v ▷ X.obj ≫ (((K.obj V).2.β X).hom).hom =
      (λ_ X.obj).hom ≫ (ρ_ X.obj).inv ≫ X.obj ◁ ι V v

namespace RepFrame

variable {K H : FDRep k G ⥤ Center (EquivariantObject G D)} [K.Monoidal] [H.Monoidal]
    (a : RepFrame K) (b : RepFrame H)

include a in
/-- Unit columns detect equality of maps out of the copower. -/
theorem hom_ext (V : FDRep k G) {Y : D} {f g : (K.obj V).1.obj ⟶ Y}
    (h : ∀ v : V, a.ι V v ≫ f = a.ι V v ≫ g) : f = g := by
  let e := Module.finBasis k V
  rw [← Category.id_comp f, ← Category.id_comp g, ← a.total V e,
    Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [Category.assoc, h]

/-- The canonical comparison `V ⊗ 𝟙_D ⟶ V ⊗ 𝟙_D` between two realizations. -/
def compare (V : FDRep k G) : (K.obj V).1.obj ⟶ (H.obj V).1.obj :=
  let e := Module.finBasis k V
  ∑ i, a.π V (e.coord i) ≫ b.ι V (e i)

@[reassoc] theorem ι_compare (V : FDRep k G) (v : V) :
    a.ι V v ≫ a.compare b V = b.ι V v := by
  let e := Module.finBasis k V
  change a.ι V v ≫ (∑ i, a.π V (e.coord i) ≫ b.ι V (e i)) = _
  rw [Preadditive.comp_sum]
  simp only [← Category.assoc, a.pair, Linear.smul_comp, Category.id_comp]
  change ∑ i, e.repr v i • b.ι V (e i) = _
  simpa only [map_sum, map_smul] using congrArg (b.ι V) (e.sum_repr v)

/-- Comparing the columns commutes with every structure map `u(g)`. -/
theorem compare_equivariant (V : FDRep k G) (g : G) :
    translate g (K.obj V).1 (H.obj V).1 (a.compare b V) = a.compare b V := by
  apply a.hom_ext V
  intro v
  obtain ⟨w, rfl⟩ := (Representation.apply_bijective V.ρ g).surjective v
  rw [← a.action, ← translate_comp g (𝟙_ (E)) (K.obj V).1 (H.obj V).1,
    ι_compare, a.action, ι_compare, b.action]

/-- The canonical comparison on equivariant objects sends `ι(v)` to `ι'(v)`. -/
def equivariantIso (V : FDRep k G) : (K.obj V).1 ≅ (H.obj V).1 :=
  isoMk ⟨a.compare b V, b.compare a V,
    a.hom_ext V (fun v => by rw [ι_compare_assoc, ι_compare, Category.comp_id]),
    b.hom_ext V (fun v => by rw [ι_compare_assoc, ι_compare, Category.comp_id])⟩
    fun g => (invariant_iff g _ _ _).mp (a.compare_equivariant b V g)

/-- A basis identifies the underlying object with the direct sum of
`dim(V)` copies of the tensor unit. -/
def basisIso [HasFiniteBiproducts D] (V : FDRep k G) {n : ℕ} (e : Module.Basis (Fin n) k V) :
    (K.obj V).1.obj ≅ ⨁ fun _ : Fin n => 𝟙_ D where
  hom := biproduct.lift fun i => a.π V (e.coord i)
  inv := biproduct.desc fun i => a.ι V (e i)
  hom_inv_id := by rw [biproduct.lift_desc]; exact a.total V e
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, a.pair, Category.comp_id]
    by_cases h : i = j
    · subst j
      simp [Module.Basis.coord_apply]
    · simp [Module.Basis.coord_apply, h, biproduct.ι_π_ne _ h]

include a in
/-- Forgetting equivariance sends the canonical copy into sums of units. -/
theorem isSumOfTensorUnits [HasFiniteBiproducts D] (V : FDRep k G) :
    IsSumOfTensorUnits (K.obj V).1.obj :=
  ⟨_, ⟨a.basisIso V (Module.finBasis k V)⟩⟩

section Tensor
variable [MonoidalPreadditive D]

include a in
/-- The family `ι(v) ⊗ id` is jointly epimorphic. -/
theorem hom_ext_right (V : FDRep k G) (X : D) {Y : D}
    {f g : (K.obj V).1.obj ⊗ X ⟶ Y}
    (h : ∀ v : V, a.ι V v ▷ X ≫ f = a.ι V v ▷ X ≫ g) : f = g := by
  let e := Module.finBasis k V
  rw [← Category.id_comp f, ← Category.id_comp g, ← id_whiskerRight, ← a.total V e,
    sum_whiskerRight, Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [comp_whiskerRight, Category.assoc, h]

include a in
/-- The family `id ⊗ ι(v)` is jointly epimorphic. -/
theorem hom_ext_left (V : FDRep k G) (X : D) {Y : D}
    {f g : X ⊗ (K.obj V).1.obj ⟶ Y}
    (h : ∀ v : V, X ◁ a.ι V v ≫ f = X ◁ a.ι V v ≫ g) : f = g := by
  let e := Module.finBasis k V
  rw [← Category.id_comp f, ← Category.id_comp g, ← whiskerLeft_id, ← a.total V e,
    whiskerLeft_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [whiskerLeft_comp, Category.assoc, h]

/-- The equivariant comparison also commutes with the full half-braidings. -/
def centralIso (V : FDRep k G) : K.obj V ≅ H.obj V := by
  let f : K.obj V ⟶ H.obj V := ⟨(a.equivariantIso b V).hom, fun X => by
    apply Hom.ext
    change (a.compare b V ⊗ₘ 𝟙 X.obj) ≫ (((H.obj V).2.β X).hom).hom =
      (((K.obj V).2.β X).hom).hom ≫ (𝟙 X.obj ⊗ₘ a.compare b V)
    rw [tensorHom_id, id_tensorHom]
    apply a.hom_ext_right V X.obj
    intro v
    rw [← comp_whiskerRight_assoc, ι_compare, b.central, ← Category.assoc (a.ι V v ▷ _), a.central,
      Category.assoc, Category.assoc, ← whiskerLeft_comp, ι_compare]⟩
  letI : IsIso f.f := (a.equivariantIso b V).isIso_hom
  exact Center.isoMk f

/-- All realizations of the canonical copy of `Rep(G)` are naturally
isomorphic in the center. The isomorphism preserves the chosen columns. -/
def iso : K ≅ H :=
  NatIso.ofComponents (a.centralIso b) fun {V W} f => by
    apply Center.ext
    apply Hom.ext
    change (K.map f).f.hom ≫ a.compare b W = a.compare b V ≫ (H.map f).f.hom
    apply a.hom_ext V
    intro v
    rw [← Category.assoc, a.naturality, ι_compare, ι_compare_assoc, b.naturality]

@[reassoc] theorem ι_iso_hom (V : FDRep k G) (v : V) :
    a.ι V v ≫ ((a.iso b).hom.app V).f.hom = b.ι V v := a.ι_compare b V v

/-- The coordinate-preserving comparison respects the tensor product
and unit. In particular it is an isomorphism of braided tensor functors. -/
instance iso_monoidal : (a.iso b).hom.IsMonoidal where
  unit := by
    apply Center.ext
    apply Hom.ext
    change (ε K).f.hom ≫ a.compare b _ = (ε H).f.hom
    rw [← a.unit, ← b.unit, ι_compare]
  tensor V W := by
    apply Center.ext
    apply Hom.ext
    change (μ K V W).f.hom ≫ a.compare b (V ⊗ W) =
      (a.compare b V ⊗ₘ a.compare b W) ≫ (μ H V W).f.hom
    apply a.hom_ext_right V _
    intro v
    apply a.hom_ext_left W _
    intro w
    apply (cancel_epi (λ_ (𝟙_ D)).inv).mp
    simp only [← Category.assoc]
    rw [Category.assoc _ (_ ◁ a.ι W w), ← tensorHom_def',
      Category.assoc _ (_ ⊗ₘ _) (a.compare b V ⊗ₘ a.compare b W), tensorHom_comp_tensorHom,
      ι_compare, ι_compare, Category.assoc _ _ (μ K V W).f.hom, a.tensor, ι_compare,
      Category.assoc, b.tensor]

/-- A natural transformation preserving all columns is unique. -/
theorem iso_hom_unique (f : K ⟶ H)
    (h : ∀ (V : FDRep k G) (v : V), a.ι V v ≫ (f.app V).f.hom = b.ι V v) :
    f = (a.iso b).hom := by
  ext V
  apply Hom.ext
  apply a.hom_ext V
  intro v
  rw [h, ι_iso_hom]

end Tensor

end RepFrame
end CatLib.EquivariantObject
