/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:58:28 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.RepresentationEmbedding

/-! # Identifying a representation functor inside the gauged category

Naturality of the extended crossing makes any vector from the tensor unit
central in the sense of `RepFrame`. Hence the remaining column identities
suffice to identify a tensor functor with the canonical inclusion of Rep(G).
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction EquivariantObject
open Functor.LaxMonoidal
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] {D : Type*} [Category* D]
    [FusionCategory k D] [Fintype (SimpleClass D)] [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {γ : FusionGrading k D G} (b : CrossedBraiding γ)
local notation "E" => EquivariantObject G D

include b in
/-- The unit columns determine the distinguished representation functor
up to a monoidal natural isomorphism. -/
theorem exists_gaugedRepIso (K : FDRep k G ⥤ E) [K.Monoidal]
    (ι : ∀ V : FDRep k G, V →ₗ[k] (𝟙_ D ⟶ (K.obj V).obj))
    (π : ∀ V : FDRep k G, (V →ₗ[k] k) → ((K.obj V).obj ⟶ 𝟙_ D))
    (pair : ∀ V : FDRep k G, ∀ (v : V) (l : V →ₗ[k] k), ι V v ≫ π V l = l v • 𝟙 _)
    (total : ∀ V : FDRep k G, ∀ {n : ℕ} (a : Module.Basis (Fin n) k V),
      ∑ i, π V (a.coord i) ≫ ι V (a i) = 𝟙 _)
    (action : ∀ (V : FDRep k G) (g : G) (v : V),
      EquivariantObject.translate g (𝟙_ E) (K.obj V) (ι V v) = ι V (V.ρ g v))
    (nat : ∀ {V W : FDRep k G} (f : V ⟶ W) (v : V),
      ι V v ≫ (K.map f).hom = ι W (f.hom.hom.hom v))
    (unit : ι (𝟙_ (FDRep k G)) (1 : k) = (ε K).hom)
    (tensor : ∀ (V W : FDRep k G) (v : V) (w : W),
      (λ_ (𝟙_ D)).inv ≫ (ι V v ⊗ₘ ι W w) ≫ (μ K V W).hom = ι (V ⊗ W) (v ⊗ₜ[k] w)) :
    ∃ e : K ≅ gaugedRep k G D, e.hom.IsMonoidal ∧
      ∀ (V : FDRep k G) (v : V), FiniteCopower.ι k V (𝟙_ D) v ≫ (e.inv.app V).hom = ι V v := by
  let := b.gauging
  let H := K ⋙ Center.ofBraided E
  let a : RepFrame H := {
    ι := ι
    π := π
    pair := pair
    total := total
    action := action
    naturality := nat
    unit := by
      change _ = 𝟙 _ ≫ (ε K).hom
      rw [Category.id_comp]
      exact unit
    tensor := fun V W v w => by
      change _ ≫ _ ≫ 𝟙 _ ≫ (μ K V W).hom = _
      rw [Category.id_comp]
      exact tensor V W v w
    central := fun V v X => by
      change ι V v ▷ X.obj ≫ (b.exchange (K.obj V).obj X).hom = _
      rw [b.exchange_left, b.exchange_unit, Category.assoc]
      rfl }
  let e := a.iso (RegularRep.frame k G D)
  let j : K ≅ gaugedRep k G D := Functor.isoWhiskerRight e (Center.forget E)
  refine ⟨j, ⟨?_,?_⟩, ?_⟩
  · have eq := congrArg (fun f => f.f) (NatTrans.IsMonoidal.unit (τ := e.hom))
    change (𝟙 _ ≫ ε K) ≫ (e.hom.app _).f = _ at eq
    change ε K ≫ (e.hom.app _).f = 𝟙 _ ≫ _
    rw [Category.id_comp] at eq ⊢
    exact eq
  · intro V W
    have eq := congrArg (fun f => f.f) (NatTrans.IsMonoidal.tensor (τ := e.hom) V W)
    change (𝟙 _ ≫ μ K V W) ≫ (e.hom.app _).f = _ at eq
    change μ K V W ≫ (e.hom.app _).f = _ ≫ 𝟙 _ ≫ _
    rw [Category.id_comp] at eq ⊢
    exact eq
  · intro V v
    have h : ι V v ≫ (j.hom.app V).hom = FiniteCopower.ι k V (𝟙_ D) v :=
      a.ι_iso_hom (RegularRep.frame k G D) V v
    rw [← h, Category.assoc]
    have t := congrArg EquivariantObject.Hom.hom (j.hom_inv_id_app V)
    exact (congrArg (fun f => ι V v ≫ f) t).trans (Category.comp_id _)

end CatLib.CrossedBraiding
