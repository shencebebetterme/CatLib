/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:37:57 +08:00
-/
import integrations.gln.PencilCover
import Lean.Util.CollectAxioms

/-! # A braid tower with specified action on the Artin generators

We retain the full action and its restriction to pure braids. Adapted from
AnabelianGeometry/GrothendieckTeichmuller/GroupTheory/BraidRelations/Part06.lean
of constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln). -/

noncomputable section
namespace CatLib.Frobenius.Gln.Pencils
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open CatLib.Frobenius.Pencil
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n : ℕ}

open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

section
variable {P R : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [TotallyDisconnectedSpace P] [Group R] [TopologicalSpace R]
  [IsTopologicalGroup R] [CompactSpace R] [TotallyDisconnectedSpace R]

private theorem sa_ph_mu_eq_conj_lp (m : ProfiniteInt₃) (f : F2) (σ : ℕ → P) (i : ℕ) :
    sa (ph P f) (mu P m) σ i =
      (ev (yy σ i) (σ i ^ 2) f)⁻¹ * GrothendieckTeichmullerTheory.lp (σ i) m * ev (yy σ i) (σ i ^ 2) f := rfl

private theorem lp_eq_zp_sq_mul (a : P) (m : ProfiniteInt₃) : GrothendieckTeichmullerTheory.lp a m = zp (a ^ 2) m * a := by
  rw [pow_two, mul_profinitePow_of_commute (Commute.refl a), GrothendieckTeichmullerTheory.lp]

private theorem lp_sq₂ (a : P) (m : ProfiniteInt₃) : GrothendieckTeichmullerTheory.lp a m ^ 2 = GrothendieckTeichmullerTheory.lp (a ^ 2) m := by
  have h : Commute a (zp (a ^ 2) m) := commute_profinitePow_right ((Commute.refl a).pow_right 2) m
  rw [lp_eq_zp_sq_mul a, h.symm.mul_pow, pow_two (zp _ _), GrothendieckTeichmullerTheory.lp]

private theorem sa_ph_mu_sq_eq_conj_lp (m : ProfiniteInt₃) (f : F2) (σ : ℕ → P) (i : ℕ) :
    sa (ph P f) (mu P m) σ i ^ 2 =
      (ev (yy σ i) (σ i ^ 2) f)⁻¹ * GrothendieckTeichmullerTheory.lp (σ i ^ 2) m * ev (yy σ i) (σ i ^ 2) f := by
  rw [sa_ph_mu_eq_conj_lp, ← lp_sq₂, pow_two, pow_two (GrothendieckTeichmullerTheory.lp _ _)]
  simp only [mul_assoc, mul_inv_cancel_left]

private theorem profinitePow_mem_closed_subgroup (S : Subgroup P) (c : IsClosed (S : Set P)) {a : P} (ha : a ∈ S)
    (m : ProfiniteInt₃) : GrothendieckTeichmullerTheory.lp a m ∈ S :=
  S.mul_mem (S.mul_mem (profinitePow_mem_of_isClosed S c ha m) (profinitePow_mem_of_isClosed S c ha m)) ha

private theorem profinitePow_prod (a : P × R) (m : ProfiniteInt₃) : GrothendieckTeichmullerTheory.lp a m = (GrothendieckTeichmullerTheory.lp a.1 m, GrothendieckTeichmullerTheory.lp a.2 m) :=
  Prod.ext (lp_map (ContinuousMonoidHom.fst P R) a m) (lp_map (ContinuousMonoidHom.snd P R) a m)

omit [CompactSpace P] [TotallyDisconnectedSpace P] in
private theorem Pur_normal (σ : ℕ → P) : (PureBraidSubgroup σ).Normal :=
  Subgroup.is_normal_topologicalClosure _

omit [CompactSpace P] [TotallyDisconnectedSpace P] in
private theorem generator_sq_mem_pure (σ : ℕ → P) (i : ℕ) : σ i ^ 2 ∈ PureBraidSubgroup σ :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩)

omit [CompactSpace P] [TotallyDisconnectedSpace P] in
private theorem jucysMurphy_mem_pure (σ : ℕ → P) (i : ℕ) : yy σ i ∈ PureBraidSubgroup σ := by
  induction i with
  | zero => exact one_mem _
  | succ i h =>
    have e : yy σ (i + 1) = σ i * yy σ i * (σ i)⁻¹ * σ i ^ 2 := by
      simp only [yy, pow_two, mul_assoc, inv_mul_cancel_left]
    rw [e]
    exact mul_mem ((Pur_normal σ).conj_mem _ h _) (generator_sq_mem_pure σ i)

private theorem twisted_generator_mul_inv_mem_pure (m : ProfiniteInt₃) (f : F2) (σ : ℕ → P) (i : ℕ) :
    sa (ph P f) (mu P m) σ i * (σ i)⁻¹ ∈ PureBraidSubgroup σ := by
  have c : IsClosed (PureBraidSubgroup σ : Set P) := Subgroup.isClosed_topologicalClosure _
  have h := ev_mem _ c (jucysMurphy_mem_pure σ i) (generator_sq_mem_pure σ i) f
  have := mul_mem (mul_mem (inv_mem h) (profinitePow_mem_of_isClosed _ c (generator_sq_mem_pure σ i) m))
    ((Pur_normal σ).conj_mem _ h (σ i))
  rw [sa_ph_mu_eq_conj_lp, lp_eq_zp_sq_mul]
  simpa only [mul_assoc] using this

omit [CompactSpace P] [TotallyDisconnectedSpace P] [CompactSpace R]
  [TotallyDisconnectedSpace R] in
private theorem yy_pair_mem_Dg (n : ℕ) (σ : ℕ → P) (τ : ℕ → R) (i : ℕ) (hi : i ≤ n) :
    (yy σ i, yy τ i) ∈ EraseStrandGraph n σ τ := by
  induction i with
  | zero => exact one_mem _
  | succ i h =>
    have g : (σ i, τ i) ∈ EraseStrandGraph n σ τ :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inl ⟨i, hi, rfl⟩))
    exact mul_mem (mul_mem g (h (Nat.le_of_succ_le hi))) g

private theorem twisted_pair_mem_graph (m : ProfiniteInt₃) (f : F2) (n : ℕ) (σ : ℕ → P) (τ : ℕ → R) (s : P →ₜ* P)
    (t : R →ₜ* R) (hs : ∀ i < n + 1, s (σ i) = sa (ph P f) (mu P m) σ i)
    (ht : ∀ i < n, t (τ i) = sa (ph R f) (mu R m) τ i) (x : P × R) (hx : x ∈ EraseStrandGraph n σ τ) :
    (s x.1, t x.2) ∈ EraseStrandGraph n σ τ := by
  have c : IsClosed (EraseStrandGraph n σ τ : Set (P × R)) := Subgroup.isClosed_topologicalClosure _
  refine Subgroup.topologicalClosure_minimal
    (t := (EraseStrandGraph n σ τ).comap (s.toMonoidHom.prodMap t.toMonoidHom)) _ ?_
    (c.preimage (s.continuous.prodMap t.continuous)) hx
  rw [Subgroup.closure_le]
  rintro x (⟨i, hi, rfl⟩ | rfl)
  · have g : (σ i, τ i) ∈ EraseStrandGraph n σ τ :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inl ⟨i, hi, rfl⟩))
    have h := ev_mem _ c (yy_pair_mem_Dg n σ τ i hi.le) (pow_mem g 2) f
    have := mul_mem (mul_mem (inv_mem h) (profinitePow_mem_closed_subgroup _ c g m)) h
    rw [ev_prod, profinitePow_prod] at this
    show (s (σ i), t (τ i)) ∈ EraseStrandGraph n σ τ
    rw [hs i (by omega), ht i hi]
    exact this
  · have g : (σ n ^ 2, (1 : R)) ∈ EraseStrandGraph n σ τ :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inr rfl))
    have h := ev_mem _ c (yy_pair_mem_Dg n σ τ n le_rfl) g f
    have := mul_mem (mul_mem (inv_mem h) (profinitePow_mem_closed_subgroup _ c g m)) h
    rw [ev_prod, profinitePow_prod] at this
    show (s (σ n ^ 2), t 1) ∈ EraseStrandGraph n σ τ
    rw [map_pow, hs n (by omega), map_one, sa_ph_mu_sq_eq_conj_lp]
    convert! this using 1
    simp [GrothendieckTeichmullerTheory.lp, one_profinitePow]
end

theorem mem_closed_subgroup_of_sq_mem (n : ℕ) (S : Subgroup (ProfiniteBraidModFullTwist n)) (c : IsClosed (S : Set (ProfiniteBraidModFullTwist n)))
    (h : ∀ i < n, sq n i ∈ S) (w : ProfiniteBraidModFullTwist n) : w ∈ S := by
  refine hat_ind c (fun g => ?_) w
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ g
  refine PresentedGroup.generated_by (artinBraidRelations n)
    (S.comap (Hat.of.comp (QuotientGroup.mk' _))) (fun j => ?_) b
  have := h j j.2
  rw [ProfiniteBraidAction.sq, ProfiniteBraidAction.sb, qq, Hat.lift_of, sd, dite_eq_left j.2] at this
  exact this

theorem apply_mul_inv_mem_PQ (m : ProfiniteInt₃) (f : F2) (n : ℕ) (s : ProfiniteBraidModFullTwist n →ₜ* ProfiniteBraidModFullTwist n)
    (hs : ∀ i < n, s (sq n i) = sa (ph _ f) (mu _ m) (sq n) i) (b : ProfiniteBraidModFullTwist n) :
    s b * b⁻¹ ∈ AuxiliaryBraidTypeOfRank n := by
  have c : IsClosed (AuxiliaryBraidTypeOfRank n : Set (ProfiniteBraidModFullTwist n)) := Subgroup.isClosed_topologicalClosure _
  have N := Pur_normal (sq n)
  let S : Subgroup (ProfiniteBraidModFullTwist n) :=
    { carrier := {b | s b * b⁻¹ ∈ AuxiliaryBraidTypeOfRank n}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        have := mul_mem ha (N.conj_mem _ hb a)
        simpa [mul_assoc] using this
      inv_mem' := fun {a} ha => by
        have := N.conj_mem _ (inv_mem ha) a⁻¹
        simpa [mul_assoc] using this }
  refine mem_closed_subgroup_of_sq_mem n S (c.preimage (s.continuous.mul continuous_inv)) (fun i hi => ?_) b
  show s (sq n i) * (sq n i)⁻¹ ∈ AuxiliaryBraidTypeOfRank n
  rw [hs i hi]
  exact twisted_generator_mul_inv_mem_pure m f _ i

abbrev Operator :=
  ∀ n, ProfiniteBraidModFullTwist n →ₜ* ProfiniteBraidModFullTwist n

def restriction (s : Operator) : BraidAuxiliaryType :=
  fun n => (s n).comp ⟨(AuxiliaryBraidTypeOfRank n).subtype, continuous_subtype_val⟩

structure Spec (m : ProfiniteInt₃) (f : F2) (s : Operator) : Prop where
  bij : ∀ n, Function.Bijective (s n)
  generator : ∀ n i, i < n → s n (sq n i) = sa (ph _ f) (mu _ m) (sq n) i
  turn : ∀ n k, k ≤ n + 1 → s n (om (sq n) k) = GrothendieckTeichmullerTheory.lp (om (sq n) k) m

variable {m : ProfiniteInt₃} {f : F2} {s : Operator}

theorem exists_spec (h : IsGrothendieckTeichmullerPair m f) : ∃ s, Spec m f s := by
  have a : Act := actOf_holds opP_holds cabling_holds (D3Of_holds w1_holds₂ dy (d2 d1))
    (LvC_holds.hopf P1.p1_all)
  choose s hb hs ho using a m f h
  exact ⟨s,hb,hs,ho⟩

theorem Spec.system (spec : Spec m f s) (H : IsGrothendieckTeichmullerPair m f) :
    IsBraidAutomorphismSystem m (restriction s) ∧ ATri (restriction s) (act m f) := by
  obtain ⟨hb, hs, ho⟩ := spec
  have M := fun n => apply_mul_inv_mem_PQ m f n (s n) (hs n)
  let β := restriction s
  have hβ : ∀ n (g : AuxiliaryBraidTypeOfRank n), β n g = s n g.1 := fun _ _ => rfl
  refine ⟨⟨fun n => (hb n).1.comp Subtype.val_injective, fun n => ?_, fun n b => ?_,
    fun n => ?_, fun n k hk => ?_⟩, 1, one_mem _, fun w g hg => ?_⟩
  · ext y
    constructor
    · rintro ⟨g, rfl⟩
      have := mul_mem (M n g.1) g.2
      rwa [inv_mul_cancel_right] at this
    · intro hy
      obtain ⟨x, rfl⟩ := (hb n).2 y
      have := mul_mem (inv_mem (M n x)) hy
      rw [mul_inv_rev, inv_inv, inv_mul_cancel_right] at this
      exact ⟨⟨x, this⟩, rfl⟩
  · refine ⟨_, M n b, fun g g' e => ?_⟩
    rw [hβ, hβ, e, inv_mul_cancel_right, map_mul, map_mul, map_inv]
  · refine ⟨1, one_mem _, fun g h e => ?_⟩
    rw [hβ, hβ, one_mul, inv_one, mul_one]
    exact twisted_pair_mem_graph m f n _ _ _ _ (hs _) (hs _) _ e
  · refine ⟨1, one_mem _, fun g e => ?_⟩
    rw [hβ, one_mul, inv_one, mul_one, e, ho n k hk]
  · rw [hβ, one_mul, inv_one, mul_one, hg]
    refine f2_ext ((s 2).comp e3) (e3.comp (act m f)) ?_ ?_ w
    · show s 2 (e3 fx) = e3 (act m f fx)
      rw [act, ev_x, lp_map, e3, ev_x, map_pow, hs 2 0 (by omega), sa_ph_mu_sq_eq_conj_lp]
      have : ev (yy (sq 2) 0) (sq 2 0 ^ 2) f = 1 := ev_der (Commute.one_left _) H.der
      rw [this, inv_one, one_mul, mul_one]
    · show s 2 (e3 fy) = e3 (act m f fy)
      have : yy (sq 2) 1 = sq 2 0 ^ 2 := by simp [yy, pow_two]
      rw [act, ev_y, map_mul, map_mul, map_inv, lp_map, e3, ev_y, map_pow, hs 2 1 (by omega),
        sa_ph_mu_sq_eq_conj_lp, this]

open Lean in
run_cmd do
  for name in [``exists_spec, ``Spec.system] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Pencils
