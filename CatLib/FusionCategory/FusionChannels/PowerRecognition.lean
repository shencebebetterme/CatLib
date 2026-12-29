/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:41:34 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.GeneratorRecognition
public import CatLib.FusionCategory.Frobenius.ActionTower

/-! # Strong monoidality detected on powers of a self-dual generator

In a parity-graded tower, no single power need contain all simple objects.
Duality moves arbitrary pairs of powers to equal degrees or adjacent ones.
The resulting compatibility on the entire family descends along retracts.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory Category
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category.{0} C] [FusionCategory k C] [Category.{0} D] [FusionCategory k D]
    {F : C ⥤ D} [F.Additive] [F.Linear k] {X : C} {Y : D} {P : TensorLink F X Y}

theorem Dual.full_pair [CharZero k] [Simple X] [ExactPairing X X] [ExactPairing Y Y]
    (d : P.Dual) (step : ∀ n, OneNew k (tower X (n+2)) (tower X n))
    (apart : ∀ n, ∀ f : tower X n ⟶ tower X (n+1), f = 0)
    (n m : ℕ) : (P.power n).FullPair (P.power m) := by
  have reduce (i j : ℕ) : (P.power i).FullPair (P.power j) ↔
      (P.power 0).FullPair (P.power (j+i)) := by
    have h := d.shift 0 j i
    rwa [Nat.zero_add] at h
  rw [reduce]
  let l := (m+n)/2
  rcases show m+n=l+l ∨ m+n=(l+1)+l by unfold l; omega with h|h
  · rw [h]
    exact (reduce l l).mp (d.full step l)
  · rw [h]
    apply (reduce l (l+1)).mp
    intro f
    rw [apart l f]
    exact lift_zero _ _

/-- The graph of a self-dual generator and compatibility with the duality
maps suffice for a strong monoidal structure, even with two parities. -/
theorem Dual.monoidal_of_powers [CharZero k] [Simple X] [ExactPairing X X] [ExactPairing Y Y]
    (d : P.Dual) (e : 𝟙_ D ≅ F.obj (𝟙_ C))
    (step : ∀ n, OneNew k (tower X (n+2)) (tower X n))
    (apart : ∀ n, ∀ f : tower X n ⟶ tower X (n+1), f = 0)
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (tower X n))) :
    Nonempty F.Monoidal := by
  obtain ⟨u,t⟩ := extend_family e P.power cover (d.full_pair step apart)
  have tensor (A : C) (n m : ℕ) :
      (u.hom.app A).app (tower X n ⊗ tower X m) =
        (((P.power n).mul (P.power m)).μ e A).hom := by
    obtain ⟨v,w,p⟩ := P.concat n m
    have hl : ((P.power n).mul (P.power m)).Lifts (P.power (n+m)) v.hom := ⟨_,p⟩
    apply (cancel_mono (F.map (A ◁ v.hom))).mp
    erw [← ChannelComparison.Labels.natR F u A v.hom]
    change _ ≫ (u.hom.app A).app (tower X (n+m)) = _
    rw [t]
    exact hl.natural e A
  have a := association_of_family u (tower X) cover (by
    intro A n m
    change (u.hom.app A).app _ ▷ _ ≫ (u.hom.app _).app _ ≫ _ =
      _ ≫ F.obj A ◁ (u.hom.app _).app _ ≫ (u.hom.app _).app _
    rw [t,t,t]
    erw [tensor]
    exact ((P.power n).μ_mul e (P.power m) A).symm)
  exact ⟨(coreMonoidalOfAssociativity F e (fun A B => (u.app A).app B)
    (ChannelComparison.Labels.natural F u) a).toMonoidal⟩

omit [IsAlgClosed k] [F.Additive] [F.Linear k] in
/-- Compare the two parenthesizations used for right translations and left actions. -/
theorem tower_level (P : TensorLink F X Y) (n : ℕ) :
    Nonempty (tower X n ≅ ActionLink.level X n) := by
  induction n with
  | zero => exact ⟨Iso.refl _⟩
  | succ n ih =>
    obtain ⟨v,_⟩ := P.concat 1 n
    rw [Nat.one_add] at v
    exact ⟨v.symm ≪≫ tensorIso (λ_ X) ih.some⟩

/-- The equivalent criterion for the right-parenthesized fusion graph. -/
theorem Dual.monoidal_of_levels [CharZero k] [Simple X] [ExactPairing X X] [ExactPairing Y Y]
    (d : P.Dual) (e : 𝟙_ D ≅ F.obj (𝟙_ C))
    (step : ∀ n, OneNew k (ActionLink.level X (n+2)) (ActionLink.level X n))
    (apart : ∀ n, ∀ f : ActionLink.level X n ⟶ ActionLink.level X (n+1), f = 0)
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (ActionLink.level X n))) :
    Nonempty F.Monoidal := by
  let u (n : ℕ) := (P.tower_level n).some
  refine d.monoidal_of_powers e ?_ ?_ ?_
  · intro n
    obtain ⟨i,hi⟩ := step n
    refine ⟨i,fun j => ?_⟩
    rw [(Linear.homCongr k (Iso.refl j.rep) (u (n+2))).finrank_eq,
        (Linear.homCongr k (Iso.refl j.rep) (u n)).finrank_eq]
    exact hi j
  · intro n f
    apply (Linear.homCongr k (u n) (u (n+1))).injective
    rw [map_zero]
    exact apart n _
  · intro i
    obtain ⟨n,⟨r⟩⟩ := cover i
    exact ⟨n,⟨⟨r.i ≫ (u n).inv,(u n).hom ≫ r.r,by simp⟩⟩⟩

end CatLib.TensorLink
