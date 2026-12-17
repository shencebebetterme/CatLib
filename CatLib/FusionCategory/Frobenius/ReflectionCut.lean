/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 05:25:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FanExchange
public import CatLib.FusionCategory.Frobenius.FiniteCharacterTest
public import CatLib.FusionCategory.Frobenius.ReflectionPair

/-! # Gluing integral characters across a reflection

A rank-one insertion cuts a cyclic word into matrix coefficients. If one side
of the cut consists of reflections commuting with the opposite side, their
rank-one parts absorb the opposite letters by integral scalars.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate
open Module Constituent External
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
local notation "tr" => LinearMap.trace ℂ V
local notation "M" => End ℂ V

/-- It suffices to test words containing the distinguished reflection at most once. -/
theorem trace_insert {g : G} {S : Finset G} (r : ScalarPlusRankOne (ρ g))
    (base : ∀ l : List G, l.toFinset ⊆ S → IsIntegral ℤ (tr (ρ l.prod)))
    (once : ∀ l : List G, l.toFinset ⊆ S → IsIntegral ℤ (tr (ρ g * ρ l.prod)))
    (l : List G) (hl : l.toFinset ⊆ insert g S) : IsIntegral ℤ (tr (ρ l.prod)) := by
  obtain ⟨a,m,u,φ,hm,pa,eq⟩ := r
  have ha : IsIntegral ℤ a := IsIntegral.of_pow hm (by rw [pa]; exact isIntegral_one)
  have coeff (x : List G) (hx : x.toFinset ⊆ S) : IsIntegral ℤ (φ ((ρ x.prod) u)) := by
    have h := once x hx
    rw [eq,add_mul,smul_mul_assoc,one_mul,map_add,map_smul,smul_eq_mul,product_form,
      LinearMap.trace_smulRight,LinearMap.comp_apply] at h
    simpa using h.sub (ha.mul (base x hx))
  let Good (L : M) : Prop :=
    (∀ x : List G, x.toFinset ⊆ S → IsIntegral ℤ (tr (ρ x.prod * L))) ∧
    ∀ x y : List G, x.toFinset ⊆ S → y.toFinset ⊆ S →
      IsIntegral ℤ (φ ((ρ x.prod) (L ((ρ y.prod) u))))
  suffices Good (ρ l.prod) by simpa using this.1 [] (by simp)
  induction l with
  | nil =>
    rw [List.prod_nil,map_one]
    refine ⟨fun x hx => by rw [mul_one]; exact base x hx,?_⟩
    intro x y hx hy
    simpa only [List.prod_append,map_mul ρ,End.mul_apply,End.one_apply] using
      coeff (x ++ y) (by rw [List.toFinset_append]; exact Finset.union_subset hx hy)
  | cons b l ih =>
    rw [List.toFinset_cons,Finset.insert_subset_iff] at hl
    have h := ih hl.2
    rw [List.prod_cons,map_mul ρ]
    rcases Finset.mem_insert.mp hl.1 with e|hb
    · rw [e,eq]
      constructor
      · intro x hx
        rw [add_mul,smul_mul_assoc,one_mul,mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul,
          LinearMap.trace_mul_comm ℂ (ρ x.prod) (_ * _),product_form,product_form,
          LinearMap.trace_smulRight,LinearMap.comp_apply,LinearMap.comp_apply]
        exact (ha.mul (h.1 x hx)).add (by simpa using h.2 [] x (by simp) hx)
      intro x y hx hy
      simp only [End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,End.one_apply,
        LinearMap.smulRight_apply,map_add,map_smul,smul_eq_mul]
      exact (ha.mul (h.2 x y hx hy)).add
        ((show IsIntegral ℤ (φ ((ρ l.prod) ((ρ y.prod) u))) by
          simpa using h.2 [] y (by simp) hy).mul (coeff x hx))
    have sub (x : List G) (hx : x.toFinset ⊆ S) : (x ++ [b]).toFinset ⊆ S := by
      simp [Finset.insert_subset_iff,hx,hb]
    constructor
    · intro x hx
      simpa only [List.prod_append,List.prod_singleton,map_mul ρ,mul_assoc] using
        h.1 _ (sub x hx)
    intro x y hx hy
    simpa only [List.prod_append,List.prod_singleton,map_mul ρ,End.mul_apply] using
      h.2 _ y (sub x hx) hy

omit [FiniteDimensional ℂ V] in
private theorem mixed {A B : Finset G} (c : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
    (q : ∀ b ∈ B, QuasiUnipotent ρ b) (P : M)
    (r : ∀ a ∈ A, ScalarPlusRankOne (ρ a) ∨ ∃ t : ℂ, IsIntegral ℤ t ∧ P * ρ a = t • P)
    (left : ∀ l : List G, l.toFinset ⊆ A → IsIntegral ℤ (tr (P * ρ l.prod)))
    (right : ∀ l : List G, l.toFinset ⊆ B → IsIntegral ℤ (tr (P * ρ l.prod)))
    (l : List G) (hl : l.toFinset ⊆ A ∪ B) : IsIntegral ℤ (tr (P * ρ l.prod)) := by
  obtain ⟨x,y,hx,hy,e⟩ := factor_word c l hl
  rw [e,map_mul ρ]
  clear e hl l
  induction x with
  | nil => simpa using right y hy
  | cons a x ih =>
    rw [List.toFinset_cons,Finset.insert_subset_iff] at hx
    rcases r a hx.1 with rank|⟨s,hs,es⟩
    case inr =>
      rw [List.prod_cons,map_mul ρ,mul_assoc (ρ a),← mul_assoc P,es,smul_mul_assoc,map_smul,
        smul_eq_mul]
      exact hs.mul (ih hx.2)
    obtain ⟨z,m,u,φ,hm,pz,h⟩ := rank
    have hz : IsIntegral ℤ z := IsIntegral.of_pow hm (by rw [pz]; exact isIntegral_one)
    let D := φ.smulRight u
    have scale (b : G) (hb : b ∈ B) : ∃ t : ℂ, IsIntegral ℤ t ∧ D * ρ b = t • D := by
      have com := (c a hx.1 b hb).map ρ
      rw [h] at com
      apply Fan.scale (q b hb) ⟨u,φ,rfl⟩
      simpa using com.sub_left ((Commute.one_left _).smul_left z)
    have absorb : ∃ t : ℂ, IsIntegral ℤ t ∧ D * ρ y.prod = t • D := by
      clear ih
      induction y with
      | nil => exact ⟨1,isIntegral_one,by simp⟩
      | cons b y step =>
        rw [List.toFinset_cons,Finset.insert_subset_iff] at hy
        obtain ⟨t,ht,et⟩ := step hy.2
        obtain ⟨s,hs,es⟩ := scale b hy.1
        exact ⟨s*t,hs.mul ht,by rw [List.prod_cons,map_mul ρ,← mul_assoc,es,smul_mul_assoc,et,mul_smul]⟩
    obtain ⟨t,ht,et⟩ := absorb
    have com : Commute x.prod y.prod := Commute.list_prod_left _ _ fun a ha =>
      Commute.list_prod_right _ _ fun b hb => c a (hx.2 (List.mem_toFinset.mpr ha))
        b (hy (List.mem_toFinset.mpr hb))
    have pure : IsIntegral ℤ (tr (P * (D * ρ x.prod))) := by
      have v := left (a::x) (by rwa [List.toFinset_cons,Finset.insert_subset_iff])
      rw [List.prod_cons,map_mul ρ,h,add_mul,smul_mul_assoc,one_mul,mul_add,mul_smul_comm,
        map_add,map_smul,smul_eq_mul] at v
      simpa [D] using v.sub (hz.mul (left x hx.2))
    rw [List.prod_cons,map_mul ρ,h,add_mul,smul_mul_assoc,one_mul,add_mul,smul_mul_assoc,
      mul_assoc D,(com.map ρ).eq,← mul_assoc D,et,smul_mul_assoc,mul_add,mul_smul_comm,
      mul_smul_comm,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    rw [← (com.map ρ).eq]
    exact (hz.mul (ih hx.2)).add (ht.mul pure)

private theorem trace_base {A B : Finset G} (c : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
    (left : ∀ l : List G, l.toFinset ⊆ A → IsIntegral ℤ (tr (ρ l.prod)))
    (right : ∀ l : List G, l.toFinset ⊆ B → IsIntegral ℤ (tr (ρ l.prod)))
    (l : List G) (hl : l.toFinset ⊆ A ∪ B) : IsIntegral ℤ (tr (ρ l.prod)) := by
  obtain ⟨x,y,hx,hy,e⟩ := factor_word c l hl
  have com : Commute x.prod y.prod := Commute.list_prod_left _ _ fun a ha =>
    Commute.list_prod_right _ _ fun b hb => c a (hx (List.mem_toFinset.mpr ha))
      b (hy (List.mem_toFinset.mpr hb))
  rw [e,map_mul ρ]
  apply integral_commuting_product _ _ (com.map ρ)
  · intro m _
    obtain ⟨z,hz,ez⟩ := WordBound.repeat_word x m
    rw [← map_pow,← ez]
    exact left z fun g h => hx (List.mem_toFinset.mpr (hz g (List.mem_toFinset.mp h)))
  intro m _
  obtain ⟨z,hz,ez⟩ := WordBound.repeat_word y m
  rw [← map_pow,← ez]
  exact right z fun g h => hy (List.mem_toFinset.mpr (hz g (List.mem_toFinset.mp h)))

/-- Only the immediate neighbors of the separating reflection on one
branch need to be reflections. -/
theorem trace_of_local_cut {g : G} {A B : Finset G} (c : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
    (rg : ScalarPlusRankOne (ρ g))
    (r : ∀ a ∈ A, ScalarPlusRankOne (ρ a) ∨ Commute g a ∧ QuasiUnipotent ρ a)
    (q : ∀ b ∈ B, QuasiUnipotent ρ b)
    (left : ∀ l : List G, l.toFinset ⊆ insert g A → IsIntegral ℤ (tr (ρ l.prod)))
    (right : ∀ l : List G, l.toFinset ⊆ insert g B → IsIntegral ℤ (tr (ρ l.prod)))
    (l : List G) (hl : l.toFinset ⊆ insert g (A ∪ B)) : IsIntegral ℤ (tr (ρ l.prod)) := by
  have base := trace_base ρ c
    (fun x h => left x (h.trans (Finset.subset_insert _ _)))
    (fun x h => right x (h.trans (Finset.subset_insert _ _)))
  apply trace_insert ρ rg base _ l hl
  obtain ⟨z,m,u,φ,hm,pz,e⟩ := rg
  have hz : IsIntegral ℤ z := IsIntegral.of_pow hm (by rw [pz]; exact isIntegral_one)
  let D := φ.smulRight u
  have part (S : Finset G) (test : ∀ l : List G, l.toFinset ⊆ insert g S →
      IsIntegral ℤ (tr (ρ l.prod))) (x : List G) (hx : x.toFinset ⊆ S) :
      IsIntegral ℤ (tr (D * ρ x.prod)) := by
    have a := test (g::x) (by rw [List.toFinset_cons]; exact Finset.insert_subset_insert g hx)
    rw [List.prod_cons,map_mul ρ,e,add_mul,smul_mul_assoc,one_mul,map_add,map_smul,smul_eq_mul] at a
    simpa [D] using a.sub (hz.mul (test x (hx.trans (Finset.subset_insert _ _))))
  intro x hx
  rw [e,add_mul,smul_mul_assoc,one_mul,map_add,map_smul,smul_eq_mul]
  refine (hz.mul (base x hx)).add (mixed ρ c q D ?_ (part A left) (part B right) x hx)
  intro a ha
  rcases r a ha with h|⟨comm,qa⟩
  · exact .inl h
  right
  apply Fan.scale qa ⟨u,φ,rfl⟩
  have h := comm.map ρ
  rw [e] at h
  simpa using h.sub_left ((Commute.one_left _).smul_left z)

/-- Integral characters glue along a common reflection when one branch consists
of reflections and the two branches commute away from the common generator. -/
theorem trace_of_cut {g : G} {A B : Finset G} (c : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
    (rg : ScalarPlusRankOne (ρ g)) (r : ∀ a ∈ A, ScalarPlusRankOne (ρ a))
    (q : ∀ b ∈ B, QuasiUnipotent ρ b)
    (left : ∀ l : List G, l.toFinset ⊆ insert g A → IsIntegral ℤ (tr (ρ l.prod)))
    (right : ∀ l : List G, l.toFinset ⊆ insert g B → IsIntegral ℤ (tr (ρ l.prod)))
    (l : List G) (hl : l.toFinset ⊆ insert g (A ∪ B)) : IsIntegral ℤ (tr (ρ l.prod)) := by
  exact trace_of_local_cut ρ c rg (fun a h => .inl (r a h)) q left right l hl

/-- A reflection cannot separate a branch with only reflection neighbors. -/
def NoReflectionCut (l : List G) : Prop :=
  ∀ g : G, ∀ A B : Finset G, insert g A ⊂ l.toFinset → insert g B ⊂ l.toFinset →
    l.toFinset ⊆ insert g (A ∪ B) → ScalarPlusRankOne (ρ g) →
    (∀ a ∈ A, ScalarPlusRankOne (ρ a) ∨ Commute g a) → ∃ a ∈ A, ∃ b ∈ B, ¬ Commute a b

theorem trace_of_short_uncut (F : TraceField ρ) (s : Set G)
    (q : ∀ g ∈ s, QuasiUnipotent ρ g)
    (test : ∀ x : List G, (∀ g ∈ x, g ∈ s) → ConnectedSupport x → NoReflectionCut ρ x →
      x.length ≤ (finrank ℂ V)^2 → ∀ μ, End.HasEigenvalue (ρ x.prod) μ → IsIntegral ℤ μ)
    (l : List G) (hl : ∀ g ∈ l, g ∈ s) : IsIntegral ℤ (tr (ρ l.prod)) := by
  induction hs : l.toFinset using Finset.strongInductionOn generalizing l with
  | _ S ih =>
    subst S
    apply WordBound.trace_of_short_connected ρ F (↑l.toFinset) _ l (fun _ => List.mem_toFinset.mpr)
    intro x hx con len μ hμ
    have sub : x.toFinset ⊆ l.toFinset := fun g h => hx g (List.mem_toFinset.mp h)
    have mem (g : G) (hg : g ∈ x.toFinset) := hl g (List.mem_toFinset.mp (sub hg))
    by_cases cut : NoReflectionCut ρ x
    · exact test x (fun g hg => mem g (List.mem_toFinset.mpr hg)) con cut len μ hμ
    unfold NoReflectionCut at cut
    push Not at cut
    obtain ⟨g,A,B,ha,hb,u,rg,r,c⟩ := cut
    have small (T : Finset G) (lt : T ⊂ x.toFinset) (y : List G) (hy : y.toFinset ⊆ T) :
        IsIntegral ℤ (tr (ρ y.prod)) := by
      have z := Finset.ssubset_of_subset_of_ssubset hy lt
      exact ih _ (Finset.ssubset_of_ssubset_of_subset z sub) y
        (fun a he => mem a (z.1 (List.mem_toFinset.mpr he))) rfl
    apply isIntegral_eigenvalue_of_integral_traces _ _ hμ
    intro m _
    obtain ⟨y,hy,e⟩ := WordBound.repeat_word x m
    rw [← map_pow,← e]
    exact trace_of_local_cut ρ c rg (fun a h => (r a h).imp_right fun e =>
        ⟨e,q a (mem a (ha.1 (Finset.mem_insert_of_mem h)))⟩)
      (fun b h => q b (mem b (hb.1 (Finset.mem_insert_of_mem h))))
      (small _ ha) (small _ hb) y (fun a h => u (List.mem_toFinset.mpr (hy a (List.mem_toFinset.mp h))))

end CatLib.Frobenius.RankOneUpdate
