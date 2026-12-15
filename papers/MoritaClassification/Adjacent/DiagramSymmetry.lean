module

public import papers.MoritaClassification.Adjacent.Universal
public import papers.MoritaClassification.Adjacent.Involution
public import CatLib.TensorCategory.Semisimple.GradingCharacter
public import CatLib.TensorCategory.Extension.TensorAut

/-! # Realization and coherence of the A₃ diagram reflection

The universal property supplies the autoequivalence. Every tensor
automorphism of the identity is trivial by the three Fibonacci splittings.
Consequently any tensor identification of the square with the identity
already satisfies the triple-product equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeRules
open CategoryTheory MonoidalCategory Actions
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C] (H : HeckeRules C)

/-- Relabel the simple objects by reversal of the diagram. -/
def reversed : HeckeRules C where
  e := sigma.trans H.e
  unit := H.unit
  sd c := by
    rw [Equiv.trans_apply, sigma_generator]
    exact H.sd _
  fusion v c j := by
    change categoryTable ℂ H.e (sigma v) (sigma (generator c)) (sigma j) = _
    rw [sigma_generator, H.fusion, ← sigma_step]

/-- Realization of the reflection does not need an order-two condition. -/
theorem reversing (universal : H.Universal) (pu : IsPseudoUnitary C) :
    ∃ F : C ⥤ C, Nonempty F.Monoidal ∧ F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence ∧
      H.Reverses F := by
  obtain ⟨e, mo, add, lin, images⟩ := H.equivalence universal H.reversed pu
  refine ⟨e.functor, mo, add, lin, inferInstance, fun c => ?_⟩
  have a := images (generator c)
  change Nonempty (e.functor.obj (H.e (generator c)).rep ≅ (H.e (sigma (generator c))).rep) at a
  rw [sigma_generator] at a
  exact a

private theorem simple_scalar (s : TensorIdentityAut C) (v : Fin 24) :
    s.simpleScalar ℂ (H.e v) = 1 := by
  have mul (i : Fin 24) (c : Color) (j : Fin 24) (h : rank24.N c i j ≠ 0) :
      s.simpleScalar ℂ (H.e j) = s.simpleScalar ℂ (H.e i) * s.simpleScalar ℂ (H.gen c) := by
    rw [← H.fusion i c j] at h
    change Module.finrank ℂ ((H.e j).rep ⟶ (H.e i).rep ⊗ (H.gen c).rep) ≠ 0 at h
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero h)
    exact s.simpleScalar_tensor ℂ _ _ _ hf
  have one (c : Color) : s.simpleScalar ℂ (H.gen c) = 1 := by
    have eq := mul (generator c) c (generator c)
      ((show ∀ d, rank24.N d (generator d) (generator d) ≠ 0 by decide +kernel) c)
    exact mul_left_cancel (eq.symm.trans (mul_one _).symm)
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases eq : v = 0
    · subst v
      exact (mul (generator s₁) s₁ 0 (by decide +kernel)).trans
        (by change s.simpleScalar ℂ (H.gen s₁) * _ = 1; rw [one, one_mul])
    obtain ⟨i,lt,c,r⟩ := (show ∀ j : Fin 24, j ≠ 0 →
      ∃ i < j, ∃ c : Color, rank24.N c i j ≠ 0 by decide +kernel) v eq
    rw [mul i c v r, ih i lt, one, one_mul]

include H in
/-- Any two tensor automorphisms of the identity agree. -/
theorem trivial_identity : Subsingleton (TensorIdentityAut C) := by
  refine ⟨fun s t => TensorIdentityAut.ext (fun X => ?_)⟩
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k := ℂ) X)
  intro i f
  obtain ⟨v,rfl⟩ := H.e.surjective i
  change f ≫ s.app X = f ≫ t.app X
  rw [s.naturality, t.naturality, s.simpleScalar_spec ℂ, t.simpleScalar_spec ℂ,
    H.simple_scalar, H.simple_scalar]

include H in
/-- Tensor comparisons to a fixed autoequivalence are unique. -/
theorem comparison_unique {F G : C ⥤ C} [F.Monoidal] [G.Monoidal] [G.IsEquivalence]
    (a b : F ≅ G) [a.hom.IsMonoidal] [b.hom.IsMonoidal] (X : C) :
    a.hom.app X = b.hom.app X := by
  let := H.trivial_identity
  let : G.asEquivalence.functor.Monoidal := inferInstanceAs G.Monoidal
  have eq := TensorIdentityAut.difference_app G.asEquivalence a b X
  rw [Subsingleton.elim (TensorIdentityAut.difference G.asEquivalence a b) 1,
    TensorIdentityAut.one_app, Category.comp_id] at eq
  exact eq

/-- A tensor square comparison is automatically a coherent involution.
The two ternary composites are monoidal isomorphisms with common target. -/
def coherent (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence]
    (q : 𝟭 C ≅ F ⋙ F) [q.hom.IsMonoidal] : Diagram.Involution F where
  sq := q
  tensor X Y := by
    change q.hom.app (X ⊗ Y) ≫ δ (F ⋙ F) X Y = _
    have h := NatTrans.IsMonoidal.tensor (τ := q.hom) X Y
    change 𝟙 _ ≫ q.hom.app (X ⊗ Y) = _ at h
    rw [Category.id_comp] at h
    rw [h, Category.assoc, μ_δ, Category.comp_id]
  unit := by
    change q.hom.app (𝟙_ C) ≫ η (F ⋙ F) = _
    have h := NatTrans.IsMonoidal.unit (τ := q.hom)
    change 𝟙 _ ≫ q.hom.app (𝟙_ C) = _ at h
    rw [Category.id_comp] at h
    rw [h, ε_η]
    rfl
  triple X := by
    let a := F.leftUnitor.symm ≪≫ Functor.isoWhiskerRight q F ≪≫ Functor.associator F F F
    let b := F.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft F q
    let : a.hom.IsMonoidal := inferInstanceAs
      (F.leftUnitor.inv ≫ Functor.whiskerRight q.hom F ≫ (Functor.associator F F F).hom).IsMonoidal
    let : b.hom.IsMonoidal := inferInstanceAs
      (F.rightUnitor.inv ≫ Functor.whiskerLeft F q.hom).IsMonoidal
    have r := H.comparison_unique a b X
    change 𝟙 _ ≫ F.map (q.hom.app X) ≫ 𝟙 _ = 𝟙 _ ≫ q.hom.app (F.obj X) at r
    simpa using r

/-- The kernel condition on tensor autoequivalences from Tang, Lemma 5.3.
It only concerns autoequivalences which act trivially on *all* simple classes. -/
def TrivialKernel (C : Type u) [Category.{0} C] [FusionCategory ℂ C] : Prop :=
  ∀ (G : C ⥤ C) [G.Monoidal] [G.IsEquivalence] [G.Additive] [G.Linear ℂ],
    (∀ i : SimpleClass C, Nonempty (G.obj i.rep ≅ i.rep)) →
      ∃ q : 𝟭 C ≅ G, q.hom.IsMonoidal

/-- Reduction to the kernel of the action on the Grothendieck ring.
Involutivity on the three generators already forces involutivity on labels. -/
theorem involution (kernel : TrivialKernel C) {F : C ⥤ C}
    [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] (swap : H.Reverses F) :
    Nonempty (Diagram.Involution F) := by
  have fixed (c : Color) : Nonempty ((F ⋙ F).obj (H.gen c).rep ≅ (H.gen c).rep) := by
    have r := swap (rev c)
    rw [(show ∀ d, rev (rev d) = d by decide +kernel) c] at r
    exact ⟨F.mapIso (swap c).some ≪≫ r.some⟩
  have all (i : SimpleClass C) : Nonempty ((F ⋙ F).obj i.rep ≅ i.rep) := by
    obtain ⟨v,rfl⟩ := H.e.surjective i
    exact H.preserves_labels H (F ⋙ F) fixed v
  obtain ⟨q,hq⟩ := kernel (F ⋙ F) all
  exact ⟨H.coherent F q⟩

/-- A coherent order-two diagram symmetry of the positive realization. -/
theorem reversing_involution (universal : H.Universal) (pu : IsPseudoUnitary C)
    (kernel : TrivialKernel C) :
    ∃ (F : C ⥤ C) (_ : F.Monoidal), F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence ∧
      H.Reverses F ∧ Nonempty (Diagram.Involution F) := by
  obtain ⟨F,⟨mo⟩,add,lin,eq,swap⟩ := H.reversing universal pu
  exact ⟨F,mo,add,lin,eq,swap,H.involution kernel swap⟩

end CatLib.MoritaClassification.HeckeRules
