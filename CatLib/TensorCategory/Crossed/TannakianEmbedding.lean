/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:59:31 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.GaugedColumns
public import CatLib.TensorCategory.Crossed.TannakianRecovery

/-! # The marked copy of Rep(G) under twisted-local recovery

The inverse equivalence on the braided side of EGNO 8.24.3 preserves
the specified symmetric subcategory. The comparison is monoidal and
identifies the actual two functors from Rep(G), including their tensorators.
-/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization

open CategoryTheory MonoidalCategory BraidedCategory RightModules FiniteGroupRepresentations
open GaloisAlgebra Functor.LaxMonoidal Functor.Monoidal
open scoped TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G] {C : Type*}
    [Category* C] [FusionCategory k C] [BraidedCategory C]
    (F : FDRep k G ⥤ C) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

local notation "A" => algebra F
local notation "D" => Modules F
local notation "ρ" => mapAction F (functionAlgebra k G) (rightTranslation k G)
local notation "L" => Monad.free (rightModuleMonad (Mon.X A))
local notation "Q" => comparison A ρ

/-- The columns of the original representation give an isomorphism
with the canonical representation functor in the gauged category. -/
theorem exists_gaugedRepIso :
    let et := functionAlgebra_connectedEtale F
    letI := et.1.1
    letI := fusion k (A).X et
    letI := SimpleClass.fintype k D
    letI : CentralMonObj (A).X := braidedCentralMonObj A
    letI : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
    letI := action F
    letI : RigidCategory D := (fusion k (A).X et).rigid
    letI : TensorGroupAction k G D := GaloisAlgebra.tensorAction k A ρ
    letI := comparisonMonoidal A ρ
    ∀ {γ : FusionGrading k D G} (_ : CrossedBraiding γ),
      ∃ e : F ⋙ Q ≅ CrossedBraiding.gaugedRep k G D, e.hom.IsMonoidal ∧
        ∀ (V : FDRep k G) (v : V), FiniteCopower.ι k V (𝟙_ D) v ≫ (e.inv.app V).hom =
          moduleColumn F V v := by
  let et := functionAlgebra_connectedEtale F
  let := et.1.1
  let := fusion k (A).X et
  let := SimpleClass.fintype k D
  let : CentralMonObj (A).X := braidedCentralMonObj A
  let : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  let := action F
  let : RigidCategory D := (fusion k (A).X et).rigid
  let : TensorGroupAction k G D := GaloisAlgebra.tensorAction k A ρ
  let := comparisonMonoidal A ρ
  intro _ γ b
  refine b.exists_gaugedRepIso (F ⋙ Q) (fun V => moduleColumns F V) (moduleRow F)
    (fun V => moduleColumn_row F V) (fun V {_} a => sum_moduleRow_column F V a) ?_
    (fun f v => moduleColumn_natural F _ f v) ?_ ?_
  · intro V g v
    apply Monad.Algebra.Hom.ext
    change actHom A ρ g⁻¹ ≫ (moduleColumn F V v).f ≫
      F.obj V ◁ F.map (FiniteGroupRepresentations.translate k G g) = _
    rw [moduleColumn_translate]
    change actHom A ρ g⁻¹ ≫ actHom A ρ g ≫ _ = _
    rw [actHom_comp_assoc, mul_inv_cancel, actHom_one, Category.id_comp]
    rfl
  · have h : (ε (L)).f = (λ_ (A).X).inv := by
      have eq := congrArg Monad.Algebra.Hom.f (ε_η (L))
      erw [CentralMonObj.free_η] at eq
      apply (cancel_mono (λ_ (A).X).hom).mp
      rw [Iso.inv_hom_id]
      exact eq
    apply Monad.Algebra.Hom.ext
    change (moduleColumn F (𝟙_ (FDRep k G)) (1 : k)).f =
      (ε (L)).f ≫ ε F ▷ (A).X
    rw [h, moduleColumn_unit]
    rfl
  · intro V W v w
    let s : 𝟙_ D ⟶ (L).obj (F.obj V) := moduleColumn F V v
    let p : 𝟙_ D ⟶ (L).obj (F.obj W) := moduleColumn F W w
    change (λ_ (𝟙_ D)).inv ≫ (s ⊗ₘ p) ≫ μ (L) (F.obj V) (F.obj W) ≫
      (L).map (μ F V W) = moduleColumn F (V ⊗ W) (v ⊗ₜ[k] w)
    rw [MonoidalCategory.tensorHom_def, unitors_inv_equal, Category.assoc,
      ← rightUnitor_inv_naturality_assoc]
    apply Monad.Algebra.Hom.ext
    have e : ((ρ_ ((L).obj (F.obj V))).inv ≫ (L).obj (F.obj V) ◁ p ≫
        μ (L) (F.obj V) (F.obj W)).f = F.obj V ◁ p.f ≫ (α_ _ _ _).inv :=
      CentralMonObj.free_tensor_vector (A).X (F.obj V) (F.obj W) p
    rw [← Category.assoc ((L).obj (F.obj V) ◁ p), ← Category.assoc (ρ_ _).inv]
    change s.f ≫ ((ρ_ ((L).obj (F.obj V))).inv ≫ (L).obj (F.obj V) ◁ p ≫
      μ (L) (F.obj V) (F.obj W)).f ≫ μ F V W ▷ (A).X = _
    rw [e, Category.assoc]
    exact (moduleColumn_tensor F V W v w).symm

end CatLib.Deequivariantization
