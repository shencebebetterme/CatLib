/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:41:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketQuotients

/-! # Repeated triangle constraints on differences of packet primitives -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
variable {W : Type} [AddCommGroup W] [Module ℂ W]



open Defect
variable (M : S → End ℂ W)

/-- A difference must vanish under each motion outside its endpoints.
At every subsequent step require all decompositions through a third mark. -/
def bridges (p q : S) : ℕ → S → S → Submodule ℂ W
  | 0, a, d => ⨅ j ∈ active p q, ⨅ (_ : j ≠ a), ⨅ (_ : j ≠ d), LinearMap.ker (M j - 1)
  | k+1, a, d => bridges p q k a d ⊓
      ⨅ c ∈ active p q, (bridges p q k a c ⊔ bridges p q k c d)

def shifts (p q a d : S) := bridges M p q 0 a a ⊔ bridges M p q 0 d d

theorem bridges_down (k : ℕ) (a d : S) :
    bridges M p q (k+1) a d ≤ bridges M p q k a d := by
  rw [bridges]
  exact inf_le_left

theorem shifts_le (k : ℕ) (a d : S) : shifts M p q a d ≤ bridges M p q k a d := by
  induction k generalizing a d with
  | zero =>
    simp only [shifts,bridges]
    apply sup_le
    · intro v h
      simp only [Submodule.mem_iInf] at *
      exact fun j hj ja _ => h j hj ja ja
    intro v h
    simp only [Submodule.mem_iInf] at *
    exact fun j hj _ jd => h j hj jd jd
  | succ k ih =>
    rw [bridges]
    refine le_inf (ih _ _) (le_iInf fun c => le_iInf fun _ => ?_)
    exact sup_le_sup (le_trans le_sup_left (ih a c)) (le_trans le_sup_right (ih c d))

variable {B M} {b : cocycles₁ B} {x : S → B} (w : WindowWitness B b x)

include w in
theorem bridge_mem (f : intertwining B p q M) (k : ℕ) {a d : S}
    (ha : a ∈ active p q) (hd : d ∈ active p q) :
    f.val (x a - x d) ∈ bridges M p q k a d := by
  induction k generalizing a d with
  | zero =>
    simp only [bridges,Submodule.mem_iInf,LinearMap.mem_ker]
    simp only [active,Finset.mem_erase] at ha hd
    exact fun j _ ja jd => off w hd.2.1 hd.1 j jd ha.2.1 ha.1 ja f
  | succ k ih =>
    rw [bridges,Submodule.mem_inf]
    refine ⟨ih ha hd,?_⟩
    simp only [Submodule.mem_iInf]
    intro c hc
    exact Submodule.mem_sup.mpr ⟨_,ih ha hc,_,ih hc hd,by rw [← map_add,sub_add_sub_cancel]⟩

variable {ι : Type} [Fintype ι] [FiniteDimensional ℂ B]
    (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) (hr : 0 < r)
    (irr : B.ρ.IsIrreducible) (pq : Gap p q) (s : Defect.Section B)
    (e : Basis ι ℂ (invisible B)) {a d : S}
local notation "L" => intertwining B p q M

include ok size hr irr pq s e in
/-- Every independent class, projected in all possible ways, contributes
independently modulo the freedom to shift the two local primitives. -/
theorem bridge_embedding (lift : CanLift B p q M) (ha : a ∈ active p q)
    (hd : d ∈ active p q) (ad : a ≠ d) (k : ℕ) :
    ∃ F : ((ι → L) × ↥(shifts M p q a d)) →ₗ[ℂ] bridges M p q k a d, Function.Injective F := by
  choose y hy using fun i => witness s ok size hr irr (e.ne_zero i)
  let H := shifts M p q a d
  let F : ((ι → L) × ↥H) →ₗ[ℂ] W := {
    toFun t := (∑ i, (t.1 i).val (y i a - y i d)) - t.2.val
    map_add' u v := by simp [Finset.sum_add_distrib,add_sub_add_comm]
    map_smul' c t := by simp [smul_sub,Finset.smul_sum] }
  have mem (t) : F t ∈ bridges M p q k a d :=
    Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => bridge_mem (hy i) (t.1 i) k ha hd)
      (shifts_le M k a d t.2.property)
  refine ⟨F.codRestrict _ mem,(injective_iff_map_eq_zero _).mpr ?_⟩
  rintro ⟨f,z⟩ h
  have eq : (∑ i, (f i).val (y i a - y i d)) - z.val = 0 := congrArg Subtype.val h
  obtain ⟨v,hv,u,hu,sum⟩ := Submodule.mem_sup.mp z.property
  simp only [bridges,Submodule.mem_iInf,LinearMap.mem_ker] at hv hu
  have zero : f = 0 := by
    apply family_lift ok size hr irr pq s e lift f (fun i => y i a) v
    intro j hj
    by_cases ja : j = a
    · subst j
      have aux := congrArg (M a - 1 : End ℂ W) ((sub_eq_zero.mp eq).trans sum.symm)
      rw [map_sum,map_add,hu a ha ad ad,add_zero] at aux
      simp only [active,Finset.mem_erase] at hd
      exact (Finset.sum_congr rfl fun i _ =>
        (evaluation (hy i) hd.2.1 hd.1 a ad a (f i)).symm).trans aux
    rw [show M j v - v = 0 from hv j hj ja ja]
    apply Finset.sum_eq_zero
    intro i _
    simp only [active,Finset.mem_erase] at ha
    change (f i).val (B.ρ (D j) (y i a) - s.lift (e i) (D j) - y i a) = 0
    rw [← solve_step (hy i) ha.2.1 ha.1 ja,sub_sub_cancel,sub_self,map_zero]
  subst f
  exact Prod.ext rfl (Subtype.ext (by simpa using eq))

end CatLib.Frobenius.External.Chord.PacketTest
