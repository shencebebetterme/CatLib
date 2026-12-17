/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:42:44 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Rigidity
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.EightOverlap
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.CrossSmall
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.TwoColumns
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.TenObstruction
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.NoSixteenEight

/-! # Maps out of the seven marked profiles of rank at least eight

The algebra homomorphism set is empty or a singleton. Its support
is a proper subrelation of componentwise comparison of the two carriers.
The rank-six target is retained conditionally in the finite test.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory Actions IntegralGram Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Actions.Model

/-- Allowed targets for a source of rank at least eight. -/
def CanEmbed (r s : Model) : Prop :=
  r = s ∨ r = .r24 ∨ (r.rank = 8 ∧ s = .r2) ∨
  (r = .r12 ∧ (s = .r2 ∨ s = .r4 ∨ s = .r6)) ∨ (r.rank = 16 ∧ s = .r4)

/-- The remaining inclusions of carriers after removing the allowed maps. -/
private theorem remaining (r s : Model) (large : 8 ≤ r.rank)
    (le : ∀ i, r.profile i ≤ s.profile i) (bad : ¬ r.CanEmbed s) :
    (r = .r10 ∧ (s = .r2 ∨ s = .r4)) ∨ (r.rank = 16 ∧ s = .r2) ∨
    (r = .r16 ∧ s = .r8) ∨ (r = .r16' ∧ s = .r8') := by
  have check : ∀ i j : Fin 10, let a := rowOrder i; let b := rowOrder j
      8 ≤ a.rank → (∀ v, a.profile v ≤ b.profile v) → ¬ a.CanEmbed b →
      (a = .r10 ∧ (b = .r2 ∨ b = .r4)) ∨ (a.rank = 16 ∧ b = .r2) ∨
      (a = .r16 ∧ b = .r8) ∨ (a = .r16' ∧ b = .r8') := by
    unfold CanEmbed
    decide +kernel
  obtain ⟨i,rfl⟩ := rowOrder.surjective r
  obtain ⟨j,rfl⟩ := rowOrder.surjective s
  exact check i j large le bad

/-- Position of the profile's rank among the nine fixed vectors. -/
def fixedIndex : Model → Fin 9
  | .r2 => 0
  | .r4 => 1
  | .r6 => 2
  | .r8 | .r8' => 3
  | .r10 => 4
  | .r12 => 5
  | .r16 | .r16' => 6
  | .r24 => 8

private theorem index_rank (r : Model) : heckeRank (fixedList r.fixedIndex) = r.rank := by
  rw [(rank_table _).1]
  cases r <;> rfl

/-- Mixed rank predicted by the two fixed vectors. -/
def mixedWidth (r s : Model) : ℕ := overlap (fixedList r.fixedIndex) (fixedList s.fixedIndex)

private theorem two_target (r : Model) (size : r.rank = 8 ∨ r.rank = 16)
    {n : ℕ} (hw : n = r.mixedWidth r2)
    (F : Matrix (Fin r2.rank) (Fin n) ℤ)
    (nn : ∀ i j, 0 ≤ F i j) (gram : F * Fᵀ = r.crossGram r2)
    (dom : ∀ j, ∃ i, F i j ≠ 0) :
    Nat.card {j // IsUnitColumn F r2.root j} = if r.rank = 8 then 1 else 0 := by
  have width : r.mixedWidth r2 = if r.rank = 8 then 6 else 4 := by
    clear gram nn dom F hw
    revert size
    cases r <;> decide +kernel
  have eq := hw.trans width
  clear hw
  subst n
  exact two_count r size F nn gram dom

private theorem cross_one (r s : Model) (diff : r ≠ s) (ok : r.CanEmbed s)
    {n : ℕ} (hw : n = r.mixedWidth s)
    (F : Matrix (Fin s.rank) (Fin n) ℤ)
    (nn : ∀ i j, 0 ≤ F i j) (gram : F * Fᵀ = r.crossGram s)
    (dom : ∀ j, ∃ i, F i j ≠ 0) : Nat.card {j // IsUnitColumn F s.root j} = 1 := by
  rcases ok with eq | reg | ⟨eight,rfl⟩ | mid | ⟨sixteen,s4⟩
  · contradiction
  · exact small_hom_count r s (.inr (.inr reg)) F nn gram
  · rw [two_target r (.inl eight) hw F nn gram dom, ite_eq_left eight]
  · exact small_hom_count r s (.inr (.inl mid)) F nn gram
  · have pair : r = .r16 ∨ r = .r16' := by
      cases r <;> first | contradiction | exact .inl rfl | exact .inr rfl
    exact small_hom_count r s (.inl ⟨pair,s4⟩) F nn gram

private theorem cross_none (r s : Model) (large : 8 ≤ r.rank)
    (le : ∀ i, r.profile i ≤ s.profile i) (bad : ¬ r.CanEmbed s)
    {n : ℕ} (hw : n = r.mixedWidth s)
    (F : Matrix (Fin s.rank) (Fin n) ℤ)
    (nn : ∀ i j, 0 ≤ F i j) (gram : F * Fᵀ = r.crossGram s)
    (dom : ∀ j, ∃ i, F i j ≠ 0) : ¬ ∃ j, IsUnitColumn F s.root j := by
  rcases remaining r s large le bad with ⟨rfl,small⟩ | ⟨sixteen,rfl⟩ | pair
  · have width : r10.mixedWidth s = if s = .r2 then 5 else 6 := by
      rcases small with rfl | rfl <;> decide +kernel
    have eq := hw.trans width
    clear hw
    subst n
    exact no_ten_small s small F nn gram dom
  · have count := two_target r (.inr sixteen) hw F nn gram dom
    rw [ite_eq_right (by omega)] at count
    rintro ⟨j,hj⟩
    exact (Nat.card_pos_iff.mpr ⟨⟨⟨j,hj⟩⟩, inferInstance⟩).ne' count
  · have width : r.mixedWidth s = 8 := by
      rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
    have eq := hw.trans width
    clear hw
    subst n
    exact no_sixteen_eight r s pair F nn gram dom

end Actions.Model

namespace HeckeCenter
universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (h : HeckeCenter C)
    (r s : Model) (A B : Mon C) (sa : IsSeparableAlgebraObject A.X)
    (sb : IsSeparableAlgebraObject B.X)
    (oa : GoldenRatio.HasMultiplicities H.e r.profile A.X)
    (ob : GoldenRatio.HasMultiplicities H.e s.profile B.X)

include h sa sb oa in
/-- A fixed marked profile of rank at least eight determines its algebra
up to a unique isomorphism. The center is needed only at rank eight. -/
theorem unique_iso (large : 8 ≤ r.rank)
    (target : GoldenRatio.HasMultiplicities H.e r.profile B.X) :
    Subsingleton (A ≅ B) ∧ Nonempty (A ≅ B) := by
  let u : (H.e 0).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep H.unit) ≪≫ fusionUnitClassRepIso ℂ
  by_cases ten : 10 ≤ r.rank
  · exact r.unique_iso_large ℂ H.e u H.sd H.fusion A B sa sb oa target ten
  have eight : r.rank = 8 := by
    revert large ten
    clear oa target
    cases r <;> decide
  have count := (r.iso_count_eight ℂ H.e u H.sd H.fusion A B sa sb oa target eight).2
  rw [h.eight_width H r eight A B sa sb oa target] at count
  apply Nat.card_eq_one_iff_unique.mp
  unfold Model.EightBounds.Allowed at count
  omega

include h sa sb oa ob in
/-- Complete test for a unital map from any of the seven large marked
profiles to any catalog profile. When it exists the map is unique. -/
theorem profile_maps (large : 8 ≤ r.rank) :
    Subsingleton (A ⟶ B) ∧ (Nonempty (A ⟶ B) ↔ r.CanEmbed s) := by
  let u : (H.e 0).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep H.unit) ≪≫ fusionUnitClassRepIso ℂ
  by_cases eq : r = s
  · subst s
    obtain ⟨t⟩ := r.iso_hom ℂ H.e u A B sa oa ob
    obtain ⟨sub, ⟨e⟩⟩ := h.unique_iso H r A B sa sb oa large ob
    exact ⟨⟨fun a b => t.symm.injective (Subsingleton.elim _ _)⟩,
      fun _ => Or.inl rfl, fun _ => ⟨t e⟩⟩
  have width : Nat.card (SimpleClass (LeftActionModules (RightModules B.X) A.X)) =
      r.mixedWidth s :=
    h.width_of_profiles H r s A B sa sb oa ob
      (isFixed_iff.mpr ⟨r.fixedIndex,rfl⟩) (isFixed_iff.mpr ⟨s.fixedIndex,rfl⟩)
      r.index_rank s.index_rank
  have fac := r.hom_factor ℂ H.e u H.sd H.fusion A B sa sb oa s ob
  obtain ⟨F, nn, gram, dom, ⟨t⟩⟩ := fac
  by_cases ok : r.CanEmbed s
  · have one := Nat.card_eq_one_iff_unique.mp
      ((Nat.card_congr t).trans (r.cross_one s eq ok width F nn gram dom))
    exact ⟨one.1, fun _ => ok, fun _ => one.2⟩
  have none (f : A ⟶ B) : False := by
    have ca : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1 :=
      (Linear.homCongr ℂ u.symm (Iso.refl _)).finrank_eq.trans ((oa 0).trans r.profile_unit)
    have cb : Module.finrank ℂ (𝟙_ C ⟶ B.X) = 1 :=
      (Linear.homCongr ℂ u.symm (Iso.refl _)).finrank_eq.trans ((ob 0).trans s.profile_unit)
    have le (i) : r.profile i ≤ s.profile i := by
      rw [← oa, ← ob]
      exact MixedGram.multiplicity_le ℂ A B sa ca cb f (H.e i).rep
    exact r.cross_none s large le ok width F nn gram dom ⟨(t f).val, (t f).property⟩
  exact ⟨⟨fun a _ => (none a).elim⟩, fun ⟨a⟩ => (none a).elim, fun yes => (ok yes).elim⟩

include h sa oa in
/-- In particular every algebra endomorphism on these profiles is the identity. -/
theorem profile_endomorphism (large : 8 ≤ r.rank) (f : A ⟶ A) : f = 𝟙 A :=
  (h.profile_maps H r r A A sa sa oa oa large).1.elim f _

end HeckeCenter

end CatLib.MoritaClassification
