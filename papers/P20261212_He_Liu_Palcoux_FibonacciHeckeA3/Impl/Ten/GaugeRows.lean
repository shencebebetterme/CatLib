/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.GaugeTransport
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.ModuleClasses

/-! # Reconstruction from scalar interchanges

The left translates are multiplicity-free. Their summand projectors
resolve the identity, so the elementary scalar equalities determine
both directions of the interchange on the entire Hom spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen.Path.Gauge

open CategoryTheory MonoidalCategory MonoidalPreadditive Actions Rows Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (D : Local H.e)
local notation "V" => atLabel H.e

private theorem left_count : ∀ c x j, rank24.paths (word x) (generator c) j =
    if j ∈ fwd (some c) x then 1 else 0 := by decide +kernel

private theorem right_count : ∀ r x j, rank24.N r x j =
    if rgt r x j then 1 else 0 := by decide +kernel

theorem left_dim (c : Color) (x j : Label) :
    Module.finrank ℂ (V j ⟶ (H.e (generator c)).rep ⊗ V x) =
      if j ∈ fwd (some c) x then 1 else 0 := by
  let := SimpleClass.fintype ℂ C
  have laws := categoryTable_laws ℂ H.e
  rw [← H.unit,H.e.symm_apply_apply] at laws
  refine (Linear.homCongr ℂ (atIso H.e H.unit _) ((H.e (generator c)).rep ◁ᵢ
    atIso H.e H.unit _)).finrank_eq.trans ?_
  exact (table_eq_paths laws H.fusion _ _ _).trans (left_count c x j)

theorem right_dim (r : Color) (x j : Label) :
    Module.finrank ℂ (V j ⟶ V x ⊗ (H.e (generator r)).rep) =
      if rgt r x j then 1 else 0 := by
  refine (Linear.homCongr ℂ (atIso H.e H.unit _) ((atIso H.e H.unit _) ▷ᵢ
    (H.e (generator r)).rep)).finrank_eq.trans ?_
  exact (H.fusion x r j).trans (right_count r x j)

private theorem pool_single {A : Type*} [AddCommMonoid A] (l : List Label)
    (nd : l.Nodup) (i : Label) (p : i ∈ l) (f : Label → A)
    (z : ∀ j, i ≠ j → f j = 0) :
    pool l f = f i := by
  rw [pool, ← List.sum_toFinset _ nd]
  exact Finset.sum_eq_single_of_mem i (List.mem_toFinset.mpr p) fun j _ e => z j e.symm

private theorem pool_filter {A : Type*} [AddCommMonoid A] (l : List Label)
    (b : Label → Bool) (f g : Label → A) (h : ∀ j ∈ l, f j = if b j then g j else 0) :
    pool l f = pool (l.filter b) g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have x := h i (List.mem_cons_self ..)
    specialize ih (fun j p => h j (List.mem_cons_of_mem _ p))
    unfold pool at ih
    cases e : b i <;> simp [pool,x,e,ih]

private theorem no_repeat : ∀ c x, (fwd (some c) x).Nodup := by decide +kernel

private theorem complete (c : Color) (x : Label) :
    pool (fwd (some c) x) (fun j => D.L.out c x j ≫ D.L.into c x j) =
      𝟙 ((H.e (generator c)).rep ⊗ V x) := by
  apply FusionCenter.hom_ext_from_simple ℂ
  intro i a
  obtain ⟨j,rfl⟩ := H.e.surjective i
  apply (cancel_epi (atIso H.e H.unit j).hom).mp
  rw [← Category.assoc, ← Category.assoc]
  generalize (atIso H.e H.unit j).hom ≫ a = g
  have d := left_dim H c x j
  by_cases s : j ∈ fwd (some c) x
  · rw [ite_eq_left s] at d
    have nz : D.L.into c x j ≠ 0 := by
      let : Simple (V j) := (regular H.e H.unit D.R).simple j
      intro z
      have h := D.L.split c x j s
      rw [z,zero_comp] at h
      exact id_nonzero _ h.symm
    obtain ⟨r,rfl⟩ := exists_smul_eq_of_finrank_eq_one d nz g
    rw [Linear.smul_comp, comp_pool, pool_single _ (no_repeat _ _) j s]
    · rw [← Category.assoc,D.L.split c x j s,Category.id_comp,Category.comp_id]
    intro k e
    rw [← Category.assoc,(regular H.e H.unit D.R).apart j k e (D.L.into c x j ≫ D.L.out c x k),zero_comp]
  rw [ite_eq_right s] at d
  have := Module.finrank_zero_iff.mp d
  rw [Subsingleton.elim g 0,zero_comp,zero_comp]

private theorem right_from (r : Color) (x j : Label)
    (f : V j ⟶ V x ⊗ (H.e (generator r)).rep) (p : rgt r x j)
    (z : ℂ) (e : f ≫ D.R.out r x j = z • 𝟙 _) : f = z • D.R.into r x j := by
  have d := (right_dim H r x j).trans (ite_eq_left p)
  let : Simple (V j) := (regular H.e H.unit D.R).simple j
  have nz : D.R.into r x j ≠ 0 := fun h => id_nonzero _ (by rw [← D.R.split _ _ _ p,h,zero_comp])
  obtain ⟨b,rfl⟩ := exists_smul_eq_of_finrank_eq_one d nz f
  rw [Linear.smul_comp,D.R.split r x j p] at e
  rw [smul_left_injective ℂ (id_nonzero _) e]

private theorem right_to (r : Color) (x j : Label)
    (f : V x ⊗ (H.e (generator r)).rep ⟶ V j) (p : rgt r x j)
    (z : ℂ) (e : D.R.into r x j ≫ f = z • 𝟙 _) : f = z • D.R.out r x j := by
  let : Simple (V j) := (regular H.e H.unit D.R).simple j
  have d := (simple_hom_finrank_swap ℂ (V j) _).symm.trans ((right_dim H r x j).trans (ite_eq_left p))
  have nz : D.R.out r x j ≠ 0 := fun h => id_nonzero _ (by rw [← D.R.split _ _ _ p,h,comp_zero])
  obtain ⟨b,rfl⟩ := exists_smul_eq_of_finrank_eq_one d nz f
  rw [Linear.comp_smul,D.R.split r x j p] at e
  rw [smul_left_injective ℂ (id_nonzero _) e]

private theorem right_pool {X Y : C} (l : List Label) (f : Label → (X ⟶ Y)) (Z : C) :
    pool l f ▷ Z = pool l (fun i => f i ▷ Z) :=
  pool_map (· ▷ Z) (by simp) (fun _ _ => by simp) l f

private def via (c r : Color) (x y' : Label) :=
  (fwd (some c) x).filter fun y => decide (rgt r y y')

private theorem resolve_front (c r : Color) (x y' : Label)
    (g : V y' ⟶ ((H.e (generator c)).rep ⊗ V x) ⊗ (H.e (generator r)).rep)
    (z : Label → ℂ) (p : ∀ y ∈ fwd (some c) x, rgt r y y' →
      g ≫ D.L.out c x y ▷ (H.e (generator r)).rep ≫ D.R.out r y y' = z y • 𝟙 _) :
    g = pool (via c r x y') fun y =>
      z y • (D.R.into r y y' ≫ D.L.into c x y ▷ (H.e (generator r)).rep) := by
  calc
    _ = g ≫ pool (fwd (some c) x) (fun j => D.L.out c x j ≫ D.L.into c x j) ▷
        (H.e (generator r)).rep := by rw [complete,id_whiskerRight,Category.comp_id]
    _ = _ := by
      rw [right_pool,comp_pool]
      apply pool_filter
      intro y hy
      rw [comp_whiskerRight, ← Category.assoc]
      by_cases f : rgt r y y'
      · rw [ite_eq_left (decide_eq_true f),right_from H D r y y' (g ≫ D.L.out c x y ▷ (H.e (generator r)).rep) f (z y)
          (by rw [Category.assoc]; exact p y hy f),Linear.smul_comp]
      have d := (right_dim H r y y').trans (ite_eq_right f)
      have := Module.finrank_zero_iff.mp d
      rw [Subsingleton.elim (g ≫ D.L.out c x y ▷ (H.e (generator r)).rep) 0]
      simp [f]

private theorem resolve_back (c r : Color) (x y' : Label)
    (g : ((H.e (generator c)).rep ⊗ V x) ⊗ (H.e (generator r)).rep ⟶ V y')
    (z : Label → ℂ) (p : ∀ y ∈ fwd (some c) x, rgt r y y' →
      D.R.into r y y' ≫ D.L.into c x y ▷ (H.e (generator r)).rep ≫ g = z y • 𝟙 _) :
    g = pool (via c r x y') fun y =>
      z y • (D.L.out c x y ▷ (H.e (generator r)).rep ≫ D.R.out r y y') := by
  calc
    _ = pool (fwd (some c) x) (fun j => D.L.out c x j ≫ D.L.into c x j) ▷
        (H.e (generator r)).rep ≫ g := by rw [complete,id_whiskerRight,Category.id_comp]
    _ = _ := by
      rw [right_pool,pool_comp]
      apply pool_filter
      intro y hy
      rw [comp_whiskerRight, Category.assoc]
      by_cases f : rgt r y y'
      · rw [ite_eq_left (decide_eq_true f),right_to H D r y y' _ f (z y) (p y hy f),Linear.comp_smul]
      let : Simple (V y') := (regular H.e H.unit D.R).simple y'
      have d := (simple_hom_finrank_swap ℂ (V y') _).symm.trans ((right_dim H r y y').trans (ite_eq_right f))
      have := Module.finrank_zero_iff.mp d
      rw [Subsingleton.elim (D.L.into c x y ▷ (H.e (generator r)).rep ≫ g) 0]
      simp [f]

private theorem rule_apply (h : Weights) (inv : Bool) (c r : Color) (x x' y y' : Label) :
    (rule h).value inv r (.leaf (some c)) x x' y' .tip ⟨y,.tip,fixed inv c r x x' y y'⟩ =
      coeff h inv c r x x' y y' := by
  by_cases e : exponent c r x x' y y' = 0 <;> simp [rule,coeff,changes,e,mon]

private theorem cross_pool {A : Type*} [AddCommMonoid A] (inv : Bool)
    (c r : Color) (x x' y' : Label) (f : Term → A) :
    pool (slide inv r (.leaf (some c)) x x' y' .tip) f =
      pool (via c r x y') (fun y => f ⟨y,.tip,fixed inv c r x x' y y'⟩) := by
  simp only [slide,cross,pool,List.map_map,Function.comp_def]
  rfl

def weighted : Weighted (regular H.e H.unit D.R) D.q := fun c => {
  inc x y _ := D.L.into c x y
  proj x y _ := D.L.out c x y
  dual := by
    intro x y p q hp hq
    cases p <;> cases q <;> try contradiction
    rw [ite_eq_left rfl]
    exact D.L.split c x y (by simpa [ok] using hp)
  front := by
    intro r x x' y' p hx hp
    cases p with
    | node => contradiction
    | tip =>
      have hy : y' ∈ fwd (some c) x' := by simpa [ok] using hp
      rw [cross_pool]
      simp only [rule_apply]
      apply resolve_front H D c r x y'
      intro y f t
      simpa only [regular,Category.assoc] using D.front c r x x' y y' hx hy f t
  back := by
    intro r x x' y' p hx hp
    cases p with
    | node => contradiction
    | tip =>
      have hy : y' ∈ fwd (some c) x' := by simpa [ok] using hp
      rw [cross_pool]
      simp only [rule_apply]
      apply resolve_back H D c r x y'
      intro y f t
      exact D.back c r x x' y y' hx hy f t }

/-- At parameter one, the weighted rows are precisely the ordinary rows. -/
def ordinary {M : Model C} (s : Weighted M 1) : Edges M := fun c => {
  inc := (s c).inc
  proj := (s c).proj
  dual := (s c).dual
  front := by
    intro r x x' y p hx hp
    simpa [standard,rule,mon] using (s c).front r x x' y p hx hp
  back := by
    intro r x x' y p hx hp
    simpa [standard,rule,mon] using (s c).back r x x' y p hx hp }

end CatLib.MoritaClassification.RankTen.Path.Gauge
