/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:46:48 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildStepMates
public import CatLib.TensorCategory.Module.HochschildWordEvaluation

/-! # The degreewise cochain isomorphism of EGNO 7.22.7

The tuples here are indexed by the contravariant equivalence of duality.
An arrow in any one slot gives the ordinary naturality square for the
endomorphism of the tensor product. The proof of surjectivity descends
the components through the coend without restricting to a set of simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite ModuleInternalHom Opposite
open scoped MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteMultitensorCategory.reverseTensor
universe v l
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [Abelian E] [Linear k E] [MonoidalCategory E] [RigidCategory E]
  [MonoidalLeftAction E C] [(actionRight E (𝟙_ C)).Additive] [(actionRight E (𝟙_ C)).Linear k]
  {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)
  (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
local notation "U" => (unmopEquiv C)
local notation "V" => Equivalence.functor (dualKernel (unmopEquiv C))
local notation "Word" => DavydovYetter.Multilinear.Word
variable (o : T.tensor.obj ⋙ actionRight E (𝟙_ C) ≅ (𝟭 C).prod (unmopEquiv C).functor ⋙ tensor C)

/-- Natural endomorphisms of the right-associated tensor product of n variables
indexed via duality. Naturality is required in every variable. -/
def tensorCochains (n : ℕ) : Submodule k ((w : Word Cᴹᵒᵖ n) → (wordPair n w).1 ⟶ (wordPair n w).1) where
  carrier := fun b => ∀ {x y : Word Cᴹᵒᵖ n} (q : Words.Step Cᴹᵒᵖ x y),
    b y ≫ q.positive = q.positive ≫ b x
  zero_mem' := by intro x y q; change 0 ≫ q.positive = q.positive ≫ 0; simp
  add_mem' := by intro a b ha hb x y q; simpa only [Pi.add_apply,Preadditive.add_comp,
    Preadditive.comp_add] using congrArg₂ (· + ·) (ha q) (hb q)
  smul_mem' := by intro r a ha x y q; simpa only [Pi.smul_apply,Linear.comp_smul,Linear.smul_comp]
    using congrArg (r • ·) (ha q)

local notation "H" => algebraKernel k h T U o

theorem wordComponents_apply (n : ℕ) (f : power (endAlgebra h) n ⟶ A) (w : Word Cᴹᵒᵖ n) :
    wordComponents k h T o n f w =
      componentEquiv k h T o n w (Words.coefficientWord (H) n w ≫ f) := by
  change componentEquiv k h T o n w (Words.components A n (𝟭 E)
      (Words.restrict (H) n (𝟭 E) f) w) = _
  rw [Words.components_restrict]
  rfl

omit [RigidCategory E] in
private theorem component_natural_iff (n : ℕ) (b : Words.Family A T V n (𝟭 E)) :
    Words.Compatible n b ↔
      (fun w => componentEquiv k h T o n w (Words.components A n (𝟭 E) b w)) ∈
        tensorCochains (C := C) k n := by
  rw [Words.compatible_iff_steps]
  constructor
  · intro hb x y q
    have eq := congrArg (q.mixedEquiv k h T o) (hb q)
    exact (q.mixed_target k h T o _).symm.trans (eq.trans (q.mixed_source k h T o _))
  · intro hb x y q
    apply (q.mixedEquiv k h T o).injective
    change q.mixedEquiv k h T o (q.target T V ≫ _) = q.mixedEquiv k h T o (q.source T V ≫ _)
    rw [q.mixed_source k h T o,q.mixed_target k h T o]
    exact hb q

/-- The image consists exactly of cochains natural in all tensor factors. -/
theorem range_wordComponents (n : ℕ) : Set.range (wordComponents k h T o n) = ↑(tensorCochains (C := C) k n) := by
  ext z
  constructor
  · rintro ⟨f,rfl⟩
    exact (component_natural_iff k h T o n _).mp (Words.restrict_compatible (H) n (𝟭 E) f)
  · intro hz
    let b := (Words.components A n (𝟭 E)).symm (fun w => (componentEquiv k h T o n w).symm (z w))
    have he w : Words.components A n (𝟭 E) b w = (componentEquiv k h T o n w).symm (z w) :=
      congrFun ((Words.components A n (𝟭 E)).apply_symm_apply _) w
    have hb : Words.Compatible n b := (component_natural_iff k h T o n _).mpr (by
      intro x y q
      change componentEquiv k h T o n y _ ≫ _ = _ ≫ componentEquiv k h T o n x _
      simp only [he,LinearEquiv.apply_symm_apply]
      exact hz q)
    obtain ⟨f,hf,_⟩ := Words.existsUnique_desc (H) n (𝟭 E) b hb
    refine ⟨f,?_⟩
    funext w
    change componentEquiv k h T o n w (Words.components A n (𝟭 E) (Words.restrict _ n (𝟭 E) f) w) = z w
    rw [hf,he,LinearEquiv.apply_symm_apply]

/-- The full linear comparison in every degree. -/
def degreeEquiv (n : ℕ) : (power (endAlgebra h) n ⟶ A) ≃ₗ[k] tensorCochains (C := C) k n := by
  let F : (power (endAlgebra h) n ⟶ A) →ₗ[k] tensorCochains (C := C) k n := {
    toFun := fun f => ⟨wordComponents k h T o n f, by
      change wordComponents k h T o n f ∈ (↑(tensorCochains (C := C) k n) : Set _)
      rw [← range_wordComponents k h T o n]
      exact ⟨f,rfl⟩⟩
    map_add' := fun f g => by ext w; change wordComponents _ _ _ _ _ (f+g) w = _; simp [wordComponents_apply,Preadditive.comp_add]
    map_smul' := fun r f => by
      apply Subtype.ext
      funext w
      change wordComponents k h T o n (r • f) w = r • wordComponents k h T o n f w
      rw [wordComponents_apply,wordComponents_apply,Linear.comp_smul,map_smul] }
  exact LinearEquiv.ofBijective F
    ⟨fun _ _ eq => (wordComponents k h T o n).injective (congrArg Subtype.val eq),
    fun b => by
      obtain ⟨f,hf⟩ := ((range_wordComponents k h T o n).symm ▸ b.property : b.val ∈ Set.range (wordComponents k h T o n))
      exact ⟨f,Subtype.ext hf⟩⟩

end CatLib.InternalHochschild
