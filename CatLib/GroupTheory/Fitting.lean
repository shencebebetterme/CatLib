/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:07:03 +08:00
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.IsSubnormal

/-! # Products of normal nilpotent subgroups and the Fitting subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.Fitting
open Subgroup Group
open scoped Classical commutatorElement
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G]

private def layer (A : Subgroup G) : ℕ → Subgroup G
  | 0 => ⊤
  | n+1 => A.lowerCentralSeries n

private instance (A : Subgroup G) [A.Normal] (m : ℕ) : (layer A m).Normal := by
  cases m <;> simp only [layer] <;> infer_instance

private theorem step (A : Subgroup G) [A.Normal] (m : ℕ) :
    ⁅layer A m,A⁆ ≤ layer A (m+1) := by
  cases m with
  | zero => exact commutator_le_right _ _
  | succ n => exact le_rfl

/-- Split each commutator according to its last factor. An occurrence
of the other factor cannot increase a normal subgroup. -/
private theorem estimate (A B : Subgroup G) [A.Normal] [B.Normal] (m n : ℕ) :
    (A ⊔ B).lowerCentralSeries (m+n) ≤ layer A m ⊔ layer B n := by
  induction m generalizing n with
  | zero => simp [layer]
  | succ m ih =>
    induction n with
    | zero => simp [layer]
    | succ n jh =>
      rw [Nat.add_succ,lowerCentralSeries_succ,commutator_sup_left]
      apply sup_le
      · rw [show m+1+n = m+(n+1) by omega]
        refine (commutator_mono (ih (n+1)) le_rfl).trans ?_
        rw [commutator_sup_right]
        exact sup_le_sup (step A m) (commutator_le_left _ _)
      · refine (commutator_mono jh le_rfl).trans ?_
        rw [commutator_sup_right]
        exact sup_le_sup (commutator_le_left _ _) (step B n)

/-- Fitting's product theorem, without a finiteness assumption. -/
theorem sup_nilpotent (A B : Subgroup G) [A.Normal] [B.Normal]
    (ha : Group.IsNilpotent A) (hb : Group.IsNilpotent B) : Group.IsNilpotent (A ⊔ B : Subgroup G) := by
  obtain ⟨m,hm⟩ := (isNilpotent_iff_lowerCentralSeries A).mp ha
  obtain ⟨n,hn⟩ := (isNilpotent_iff_lowerCentralSeries B).mp hb
  have e := estimate A B (m+1) (n+1)
  rw [layer,layer,hm,hn,sup_bot_eq] at e
  exact isNilpotent_of_lowerCentralSeries_eq_bot (bot_unique e)

def fitting (G : Type*) [Group G] : Subgroup G :=
  sSup {A : Subgroup G | A.Normal ∧ Group.IsNilpotent A}

theorem le_fitting {A : Subgroup G} [A.Normal] (h : Group.IsNilpotent A) :
    A ≤ fitting G := le_sSup (show A.Normal ∧ Group.IsNilpotent A from ⟨inferInstance,h⟩)


private theorem sSup_nilpotent [Finite G] (S : Set (Subgroup G))
    (good : ∀ A ∈ S, A.Normal ∧ Group.IsNilpotent A) :
    (sSup S).Normal ∧ Group.IsNilpotent ↥(sSup S) := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => rw [sSup_empty]; exact ⟨inferInstance,inferInstance⟩
  | @insert a s _ _ ih =>
    rw [sSup_insert]
    have h := good a (Set.mem_insert _ _)
    have t := ih fun b hb => good _ (Set.mem_insert_of_mem _ hb)
    let := h.1
    let := t.1
    exact ⟨inferInstance,sup_nilpotent _ _ h.2 t.2⟩

variable [Finite G]
instance fitting_nilpotent : Group.IsNilpotent (fitting G) :=
  (sSup_nilpotent _ (fun _ h => h)).2

instance fitting_characteristic : (fitting G).Characteristic := by
  apply characteristic_iff_map_le.mpr
  intro e
  have n : (fitting G).Normal := (sSup_nilpotent _ (fun _ h => h)).1
  let := n.map e.toMonoidHom e.surjective
  exact le_fitting (Group.nilpotent_of_mulEquiv ((fitting G).equivMapOfInjective _ e.injective))

/-- Fitting subgroups are monotone along a subnormal chain. -/
theorem map_fitting_le {H : Subgroup G} (h : H.IsSubnormal) :
    (fitting H).map H.subtype ≤ fitting G := by
  induction h with
  | top =>
    have s : Function.Surjective (⊤ : Subgroup G).subtype := fun x => ⟨⟨x,trivial⟩,rfl⟩
    let := (Subgroup.normal_of_characteristic (fitting (⊤ : Subgroup G))).map _ s
    exact le_fitting (Group.nilpotent_of_mulEquiv
      ((fitting (⊤ : Subgroup G)).equivMapOfInjective _ (subtype_injective _)))
  | step H K hk _ hn ih =>
    let J := H.subgroupOf K
    let e : H ≃* J := (subgroupOfEquivOfLe hk).symm
    have sub : (fitting H).map e.toMonoidHom ≤ fitting J := by
      let := (Subgroup.normal_of_characteristic (fitting H)).map e.toMonoidHom e.surjective
      exact le_fitting (Group.nilpotent_of_mulEquiv ((fitting H).equivMapOfInjective _ e.injective))
    have sub' : (fitting J).map J.subtype ≤ fitting K :=
      le_fitting (Group.nilpotent_of_mulEquiv ((fitting J).equivMapOfInjective _ J.subtype_injective))
    refine le_trans ?_ ih
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(e x).val,sub' ⟨e x,sub ⟨x,hx,rfl⟩,rfl⟩,rfl⟩

theorem subnormal_of_nilpotent [Group.IsNilpotent G] (H : Subgroup G) :
    H.IsSubnormal := by
  induction H using WellFoundedGT.induction with
  | ind H ih =>
    by_cases e : H = ⊤
    · rw [e]; exact .top
    have t : H < normalizer (H : Set G) := normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.mpr e)
    exact .step _ _ t.le (ih _ t) ((normal_subgroupOf_iff_le_normalizer t.le).mpr le_rfl)

/-- The normal closure criterion in finite groups. -/
theorem normalClosure_iff (H : Subgroup G) :
    Group.IsNilpotent (normalClosure (H : Set G)) ↔ H.IsSubnormal ∧ Group.IsNilpotent H := by
  constructor
  · intro h
    let K := normalClosure (H : Set G)
    have t : H ≤ K := le_normalClosure
    exact ⟨(subnormal_of_nilpotent (H.subgroupOf K)).trans t (normalClosure_normal.isSubnormal),
      Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe t)⟩
  · rintro ⟨h,n⟩
    have e : H ≤ fitting G := by
      intro x hx
      exact map_fitting_le h ⟨⟨x,hx⟩,le_fitting (A := (⊤ : Subgroup H)) inferInstance trivial,rfl⟩
    exact Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe
      (show normalClosure (H : Set G) ≤ fitting G from normalClosure_le_normal e))

end CatLib.Fitting
