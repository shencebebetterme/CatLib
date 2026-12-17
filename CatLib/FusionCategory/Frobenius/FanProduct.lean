/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:28:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SparseFan

/-! # A simultaneous test on products of incident twist differences -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ (orderedMoving (n := n) r 1 S) V}
local notation "T" => bothEnds (S := S) n r
local notation "D" => delta τ

def mixedKernel (τ : Representation ℂ (orderedMoving (n := n) r 1 S) V) (a : S) :
    Submodule ℂ V where
  carrier := {u | ∀ i j, i ≠ j → delta τ a i (delta τ a j u) = 0}
  zero_mem' := fun _ _ _ => by rw [map_zero,map_zero]
  add_mem' := fun {x y} h k i j ne => by rw [map_add,map_add,h i j ne,k i j ne,add_zero]
  smul_mem' := fun t x h i j ne => by rw [map_smul,map_smul,h i j ne,smul_zero]

variable [FiniteDimensional ℂ V]

theorem SparseFans.mixed (h : SparseFans τ) (a : S) :
    2*S.card ≤ finrank ℂ (mixedKernel τ a) + 7 := by
  obtain ⟨L,dim,lines⟩ := h a
  have le : L ≤ mixedKernel τ a := by
    intro u hu i j ne
    obtain ⟨z,hz,t⟩ := lines j
    obtain ⟨c,e⟩ := t u hu
    change D a i ((τ (T a j) - 1) u) = 0
    rw [← e,map_smul,show D a i z = 0 from hz i ne,smul_zero]
  exact dim.trans (Nat.add_le_add_right (Submodule.finrank_mono le) _)

theorem SparseFans.product_rank (h : SparseFans τ) (a i j : S) (ne : i ≠ j) :
    2*S.card + finrank ℂ (LinearMap.range (D a i * D a j)) ≤ finrank ℂ V + 7 := by
  have le : mixedKernel τ a ≤ LinearMap.ker (D a i * D a j) := fun _ e => e i j ne
  have := Submodule.finrank_mono le
  have := h.mixed a
  have := LinearMap.finrank_range_add_finrank_ker (D a i * D a j)
  omega

theorem SparseFans.shared_kernel (h : SparseFans τ) (a i : S)
    (maximal : 2*S.card + finrank ℂ (LinearMap.range (D a i)) = finrank ℂ V + 8) :
    LinearMap.ker (D a i) ≤ mixedKernel τ a := by
  obtain ⟨L,dim,lines⟩ := h a
  obtain ⟨z,_,im⟩ := lines i
  let f := (D a i).comp L.subtype
  have sub : LinearMap.range f ≤ Submodule.span ℂ {z} := by
    rintro _ ⟨v,rfl⟩
    exact Submodule.mem_span_singleton.mpr (im v v.property)
  have low : finrank ℂ (LinearMap.range f) ≤ 1 := by
    apply (Submodule.finrank_mono sub).trans
    by_cases e : z = 0
    · rw [Submodule.span_singleton_eq_bot.mpr e,finrank_bot]; omega
    exact (finrank_span_singleton e).le
  let u : LinearMap.ker f →ₗ[ℂ] LinearMap.ker (D a i) :=
    (L.subtype.comp (LinearMap.ker f).subtype).codRestrict _ (fun y => y.property)
  have inj : Function.Injective u := by
    rintro ⟨⟨v,hv⟩,g⟩ ⟨⟨t,ht⟩,g₁⟩ e
    have z : v = t := congrArg Subtype.val e
    subst t
    rfl
  have surj : Function.Surjective u := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp inj
    have := LinearMap.finrank_le_finrank_of_injective inj
    have := LinearMap.finrank_range_add_finrank_ker f
    have := LinearMap.finrank_range_add_finrank_ker (D a i)
    omega
  intro v hv
  obtain ⟨y,e⟩ := surj ⟨v,hv⟩
  have m : v ∈ L := (show (y.val : V) = v from congrArg Subtype.val e) ▸ y.val.property
  intro j k ne
  obtain ⟨w,hw,t⟩ := lines k
  obtain ⟨c,eq⟩ := t v m
  change D a j ((τ (T a k) - 1) v) = 0
  rw [← eq,map_smul,show D a j w = 0 from hw j ne,smul_zero]

theorem joint_of_mixed {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 6 ≤ S.card)
    (ss : B.ρ.IsSemisimpleRepresentation) (a : S)
    (small : finrank ℂ (mixedKernel B.ρ a) + 7 < 2*S.card) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  apply joint_of_simple_subrepresentations _ B ss
  intro C _ irr i inj eq γ hγ
  by_contra bad
  choose y hy using omitted C γ ok (by omega) hγ
  have w : WindowWitness C γ y := ⟨hr,ok,by omega,irr,hγ,bad,hy⟩
  have d (j : S) (v : C) : delta B.ρ a j (i v) = i (delta C.ρ a j v) := by
    simp only [delta,LinearMap.sub_apply,End.one_apply,map_sub,eq]
  let f : mixedKernel C.ρ a →ₗ[ℂ] mixedKernel B.ρ a :=
    (i.comp (mixedKernel C.ρ a).subtype).codRestrict _ (by
      rintro ⟨v,hv⟩ j k ne
      change delta B.ρ a j (delta B.ρ a k (i v)) = 0
      rw [d,d,hv j k ne,map_zero])
  have fi : Function.Injective f := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  have := LinearMap.finrank_le_finrank_of_injective fi
  have := (w.sparse_fans size).mixed a
  omega

end CatLib.Frobenius.External.Chord
