/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:58:10 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ArtinBraid
public import Mathlib.GroupTheory.PGroup

/-! # Finite braid images and transport by braided tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false

variable {A B H K : Type*} [Group A] [Group B] [Group H] [Group K]

/-- A representation dominated by an auxiliary action on a covering group
has image a quotient of a subgroup of the auxiliary target. -/
theorem range_quotient (q : A →* B) (hq : Function.Surjective q)
    (f : A →* H) (g : B →* K) (h : ∀ a, f a = 1 → g (q a) = 1) :
    ∃ π : f.range →* g.range, Function.Surjective π := by
  let F := f.rangeRestrict
  let T := g.rangeRestrict.comp q
  have le : F.ker ≤ T.ker := by
    intro a ha
    exact Subtype.ext (h a (congrArg Subtype.val (show F a = 1 from ha)))
  obtain ⟨r,hr⟩ := f.rangeRestrict_surjective.hasRightInverse
  refine ⟨F.liftOfRightInverse r hr ⟨T,le⟩,?_⟩
  intro z
  obtain ⟨b,rfl⟩ := g.rangeRestrict_surjective z
  obtain ⟨a,rfl⟩ := hq b
  exact ⟨F a,F.liftOfRightInverse_comp_apply r hr ⟨T,le⟩ a⟩

theorem finite_range (q : A →* B) (hq : Function.Surjective q)
    (f : A →* H) (g : B →* K) (h : ∀ a, f a = 1 → g (q a) = 1)
    [Finite f.range] : Finite g.range := by
  obtain ⟨π,hπ⟩ := range_quotient q hq f g h
  exact Finite.of_surjective π hπ

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]

abbrev tensorPower (X : C) := InvolutiveCrossing.power (tensorRight X) (𝟙_ C)
abbrev rep (X : C) := action X (𝟙_ C)
abbrev pureRep (X : C) (n : ℕ) := (rep X n).comp (endpointPerm n).ker.subtype

/-- Property F for arbitrary braided monoidal categories. -/
def PropertyF (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] : Prop :=
  ∀ (X : C) (n : ℕ), Finite (rep X n).range

theorem pure_iff (X : C) (n p : ℕ) :
    IsPGroup p (pureRep X n).range ↔
      ∀ b : GroupOn n, endpointPerm n b = 1 → ∃ m : ℕ, rep X n (b ^ (p^m)) = 1 := by
  constructor
  · intro h b hb
    obtain ⟨m,hm⟩ := h ((pureRep X n).rangeRestrict ⟨b,hb⟩)
    refine ⟨m,?_⟩
    rw [← map_pow] at hm
    exact congrArg Subtype.val hm
  · rintro h ⟨_,⟨b,hb⟩,rfl⟩
    obtain ⟨m,hm⟩ := h b hb
    rw [map_pow] at hm
    exact ⟨m,Subtype.ext hm⟩

variable (F : C ⥤ D) [F.Braided] (X : C)

def comparison : ∀ n, tensorPower (F.obj X) n ≅ F.obj (tensorPower X n)
  | 0 => εIso F
  | n+1 => whiskerRightIso (comparison n) (F.obj X) ≪≫ μIso F _ X

theorem map_last (V : C) :
    (lastCrossing (F.obj X) (F.obj V)).hom ≫ μ F V X ▷ F.obj X ≫ μ F (V ⊗ X) X =
    μ F V X ▷ F.obj X ≫ μ F (V ⊗ X) X ≫ F.map (lastCrossing X V).hom := by
  simp only [lastCrossing,Iso.trans_hom,whiskerLeftIso_hom,Iso.symm_hom]
  rw [F.map_comp,F.map_comp,Functor.LaxMonoidal.associativity_assoc,
    Category.assoc,Category.assoc,← Functor.LaxMonoidal.associativity_inv,
    ← whiskerLeft_comp_assoc,← Functor.LaxBraided.braided (F := F),
    whiskerLeft_comp_assoc,μ_natural_right_assoc]

theorem map_crossing (n i : ℕ) (hi : i+1 < n) :
    (crossing (F.obj X) (𝟙_ D) n i).hom ≫ (comparison F X n).hom =
      (comparison F X n).hom ≫ F.map (crossing X (𝟙_ C) n i).hom := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | succ i =>
      let c := (comparison F X n).hom
      change (crossing _ _ n i).hom ▷ _ ≫ c ▷ _ ≫ μ F _ X =
        (c ▷ _ ≫ μ F _ X) ≫ F.map ((crossing X (𝟙_ C) n i).hom ▷ X)
      rw [← comp_whiskerRight_assoc, ih i (by omega), comp_whiskerRight,
        Category.assoc, Category.assoc, μ_natural_left]
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        let c := (comparison F X n).hom
        let a := μ F (tensorPower X n) X
        change (lastCrossing _ _).hom ≫ (c ▷ _ ≫ a) ▷ _ ≫ μ F _ X =
          ((c ▷ _ ≫ a) ▷ _ ≫ μ F _ X) ≫ F.map (lastCrossing X (tensorPower X n)).hom
        have h := lastCrossing_natural (F.obj X) c
        change (c ▷ _) ▷ _ ≫ (lastCrossing _ _).hom = (lastCrossing _ _).hom ≫ (c ▷ _) ▷ _ at h
        unfold a
        rw [comp_whiskerRight,Category.assoc,← Category.assoc,← h,Category.assoc,
          map_last,Category.assoc,Category.assoc]

theorem map_rep {n : ℕ} (b : GroupOn n) :
    (rep (F.obj X) n b).asIso.hom ≫ (comparison F X n).hom =
      (comparison F X n).hom ≫ F.map (rep X n b).asIso.hom := by
  have hb : b ∈ Subgroup.closure (Set.range (generator n)) := by
    rw [generator, PresentedGroup.closure_range_of]; trivial
  induction hb using Subgroup.closure_induction with
  | mem _ hi =>
    obtain ⟨i,rfl⟩ := hi
    rw [rep,rep,action_generator,action_generator]
    exact map_crossing F X n i (by omega)
  | one => simp
  | mul a b _ _ ha hb =>
    rw [map_mul,map_mul,Aut.mul_asIso,Aut.mul_asIso,Iso.trans_hom,Iso.trans_hom,
      Category.assoc,ha,← Category.assoc,hb,Category.assoc,F.map_comp]
  | inv a _ ha =>
    apply (cancel_epi (rep (F.obj X) n a).asIso.hom).mp
    rw [map_inv,map_inv,Aut.inv_asIso,Aut.inv_asIso,Iso.symm_hom,Iso.symm_hom,
      Iso.hom_inv_id_assoc,← Category.assoc,ha,Category.assoc,← F.map_comp,
      Iso.hom_inv_id,F.map_id,Category.comp_id]

theorem map_kernel [F.Faithful] {n : ℕ} (b : GroupOn n)
    (e : rep (F.obj X) n b = 1) : rep X n b = 1 := by
  apply Aut.ext; apply Iso.ext; apply F.map_injective
  apply (cancel_epi (comparison F X n).hom).mp
  rw [← map_rep,e]
  simp

theorem PropertyF.of_faithful [F.Faithful] (h : PropertyF D) : PropertyF C := by
  intro Y n
  have := h (F.obj Y) n
  exact finite_range (MonoidHom.id _) Function.surjective_id (rep (F.obj Y) n)
    (rep Y n) (map_kernel F Y)

end CatLib.ArtinBraid
