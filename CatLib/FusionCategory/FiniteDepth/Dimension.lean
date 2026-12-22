/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:02:47 +08:00
-/
module

public import CatLib.FusionCategory.FiniteDepth.Fusion
public import CatLib.FusionCategory.Dimension.FiniteSum

/-! # Recognizing the generator dimension by positive weights on the summands -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteDepth
open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace System
variable {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    {k : Type} [Field k] [Preadditive C] [Linear k C] {I : Type} {X : C}

variable (D : System k I X) [MonoidalPreadditive C] [MonoidalLinear k C]
  [ExactPairing X X] [Finite I] [IsAlgClosed k]
  (u : Function.Bijective (algebraMap k (End (𝟙_ C))))

/-- Test only the action of the generator, using resolutions in the original category. -/
def Scales (d : I → ℝ) (r : ℝ) : Prop :=
  ∀ (i : I) (n : ℕ) (a : Fin n → I)
    (p : ∀ t, X ⊗ D.obj i ⟶ D.obj (a t)) (q : ∀ t, D.obj (a t) ⟶ X ⊗ D.obj i),
    ∑ t, p t ≫ q t = 𝟙 _ → (∀ t, q t ≫ p t = 𝟙 _) → r * d i = ∑ t, d (a t)

attribute [local instance] Abelian.hasFiniteBiproducts

include u in
theorem step (i : I) :
    letI := D.schur.abelian
    letI := D.rigid
    letI := D.fusion u
    let F := Mat_.embedding (Part X)
    ∃ (n : ℕ) (a : Fin n → I)
      (p : ∀ t, X ⊗ D.obj i ⟶ D.obj (a t)) (q : ∀ t, D.obj (a t) ⟶ X ⊗ D.obj i),
      ∑ t, p t ≫ q t = 𝟙 _ ∧ (∀ t, q t ≫ p t = 𝟙 _) ∧
      fusionFPDim k (tensorGenerator X) * fusionFPDim k (F.obj (D.label i)) =
        ∑ t, fusionFPDim k (F.obj (D.label (a t))) := by
  let := D.schur.abelian
  let := D.rigid
  let := D.fusion u
  let F := Mat_.embedding (Part X)
  let Y := basic X ⊗ D.label i
  obtain ⟨n,V,s,⟨e⟩⟩ := D.schur.semisimple (F.obj Y)
  choose a c using fun t => D.schur.exists_iso_embedding (V t)
  let Z (t) := F.obj (D.label (a t))
  let b : F.obj Y ≅ ⨁ Z := e ≪≫ biproduct.mapIso (fun t => (c t).some.symm)
  let p (t) := F.preimage (b.hom ≫ biproduct.π Z t)
  let q (t) := F.preimage (biproduct.ι Z t ≫ b.inv)
  have total : ∑ t, p t ≫ q t = 𝟙 Y := by
    apply F.map_injective
    simp only [p,q,F.map_sum,F.map_comp,F.map_preimage,F.map_id,Category.assoc,
      ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π Z _) (biproduct.ι Z _) b.inv]
    rw [← Preadditive.sum_comp,biproduct.total,Category.id_comp,Iso.hom_inv_id]
  have split (t) : q t ≫ p t = 𝟙 _ := by
    apply F.map_injective
    simp [p,q,Z]
  refine ⟨n,a,fun t => (p t).hom,fun t => (q t).hom,?_,?_,?_⟩
  · have h := congrArg (summand X).ι.map total
    rw [Functor.map_sum,CategoryTheory.Functor.map_id] at h
    exact h
  · exact fun t => congrArg (summand X).ι.map (split t)
  · rw [← fusionFPDim_tensor]
    exact fusionFPDim_of_decomposition k ((CategoryTheory.Functor.Monoidal.μIso F
      (basic X) (D.label i)) ≪≫ b)

private theorem compare_weights {J : Type} [Finite J] [Nonempty J] (f g : J → ℝ)
    (a b : ℝ) (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i)
    (eq : ∀ i, ∃ (n : ℕ) (t : Fin n → J),
      a * f i = ∑ j, f (t j) ∧ b * g i = ∑ j, g (t j)) : a ≤ b := by
  let := Fintype.ofFinite J
  obtain ⟨i,_,m⟩ := Finset.exists_max_image Finset.univ (fun i => f i / g i) Finset.univ_nonempty
  obtain ⟨n,t,h,k⟩ := eq i
  apply le_of_mul_le_mul_right _ (hf i)
  calc
    _ = ∑ j, f (t j) := h
    _ ≤ ∑ j, (f i / g i) * g (t j) :=
      Finset.sum_le_sum fun j _ => (div_le_iff₀ (hg (t j))).mp (m _ (Finset.mem_univ _))
    _ = b * f i := by
      rw [← Finset.mul_sum,← k,mul_left_comm,div_mul_cancel₀ _ (hg i).ne']

include u in
theorem dimension {d : I → ℝ} {r : ℝ} (pos : ∀ i, 0 < d i) (s : D.Scales d r) :
    letI := D.schur.abelian
    letI := D.rigid
    letI := D.fusion u
    fusionFPDim k (tensorGenerator X) = r := by
  let := D.schur.abelian
  let := D.rigid
  let := D.fusion u
  let F := Mat_.embedding (Part X)
  let f (i) := fusionFPDim k (F.obj (D.label i))
  have hf (i) : 0 < f i := by
    have : Simple (F.obj (D.label i)) := D.schur.simple_embedding i
    exact fusionFPDim_pos_of_nonzero k _ (Simple.not_isZero _)
  have : Nonempty I := ⟨D.schur.simpleEquiv.symm (fusionUnitClass (C:=Envelope X) k)⟩
  apply le_antisymm
  · apply compare_weights f d _ _ hf pos
    intro i
    obtain ⟨n,a,p,q,h,t,v⟩ := D.step u i
    exact ⟨n,a,v,s i n a p q h t⟩
  · apply compare_weights d f _ _ pos hf
    intro i
    obtain ⟨n,a,p,q,h,t,v⟩ := D.step u i
    exact ⟨n,a,s i n a p q h t,v⟩

end System

end CatLib.FiniteDepth
