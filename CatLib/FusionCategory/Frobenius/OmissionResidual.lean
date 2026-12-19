/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:36:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OmissionBound
public import CatLib.FusionCategory.Frobenius.FacePrimitive

/-! # Injectivity on all primitives omitting a single mark -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.Defect
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "T" => bothEnds (S := S) n r

variable {B} (s : Section B)

/-- Keep the entire vector space of local primitives, including the
directions in which a primitive of the zero class can vary. -/
def Section.error (i j : S) : s.solutions {t | t ≠ i} →ₗ[ℂ] B where
  toFun z := s.lift z.val.2 (T i j) - changeMap B i j z.val.1
  map_add' u v := by
    simp only [Submodule.coe_add,Prod.snd_add,Prod.fst_add,map_add]
    exact add_sub_add_comm _ _ _ _
  map_smul' a x := by
    simp only [Submodule.coe_smul_of_tower,Prod.smul_snd,Prod.smul_fst,map_smul,smul_sub]
    rfl

variable [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (size : 6 ≤ S.card)

include w in
omit [FiniteDimensional ℂ B] in
theorem Section.homogeneous_lift (a : invisible B) :
    ∃ (β : cocycles₁ B) (y : S → B) (c : ℂ),
      WindowWitness B β y ∧ c • β = s.lift a ∧ (c = 0 → a = 0) := by
  by_cases h : a = 0
  · exact ⟨b,x,0,w,by rw [zero_smul,h,map_zero],fun _ => h⟩
  have loc := s.localClass a
  choose y hy using omitted B (s.lift a) w.ok w.size loc
  exact ⟨s.lift a,y,1,⟨w.level,w.ok,w.size,w.irr,loc,
    fun e => h (Subtype.ext ((s.eq a).symm.trans e)),hy⟩,one_smul _ _,fun e => (one_ne_zero e).elim⟩

include w size in
theorem Section.error_injective {i m j : S} (ij : i ≠ j)
    (im : CyclicGap i m ∨ CyclicGap m i) (mj : CyclicGap m j ∨ CyclicGap j m) :
    Function.Injective (s.error i j) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨⟨v,a⟩,hv⟩ h
  obtain ⟨β,y,c,u,hc,zero⟩ := s.homogeneous_lift w a
  have test (k l : S) (e : B.ρ (T k l) v - v = s.lift a (T k l)) :
      delta (homogeneous β) k l (v,c) = 0 := by
    apply sub_eq_zero.mpr
    change (B.ρ (T k l) v - c • β (T k l),c) = _
    have t : c • β (T k l) = s.lift a (T k l) := DFunLike.congr_fun hc _
    rw [t,← e,sub_sub_cancel,End.one_apply]
  have side : delta (homogeneous β) i m = 0 := by
    rcases im with g|g
    · exact u.side_next size g
    rw [u.rules.symm]
    exact u.side_next size g
  have left (k : S) : delta (homogeneous β) k m (v,c) = 0 := by
    by_cases e : k = i
    · rw [e,side,LinearMap.zero_apply]
    exact test _ _ (hv k m e (im.elim (fun g => g.ne.symm) (fun g => g.ne)))
  have right (k : S) : delta (homogeneous β) k j (v,c) = 0 := by
    by_cases e : k = i
    · subst k
      exact test _ _ (sub_eq_zero.mp h).symm
    exact test _ _ (hv k j e ij.symm)
  have eq : (v,c) = 0 := by
    rcases mj with g|g
    · exact u.packet_zero_next g (by rintro k l (rfl|rfl); exact left k; exact right k)
    exact u.packet_zero_next g (by rintro k l (rfl|rfl); exact right k; exact left k)
  have hv0 : v = 0 := congrArg Prod.fst eq
  have hc0 : c = 0 := congrArg Prod.snd eq
  exact Subtype.ext (Prod.ext hv0 (zero hc0))

theorem Section.single_count [FiniteDimensional ℂ (invisible B)]
    (ok : S ⊆ Finset.Icc 1 n) (sz : 5 ≤ S.card) (i : S) :
    finrank ℂ (s.solutions {t | t ≠ i}) =
      finrank ℂ (fixed B i i) + finrank ℂ (invisible B) := by
  rw [s.count ok sz (R := {t | t ≠ i}) (i := i) (fun h => h rfl)]
  have e : directions B {t | t ≠ i} = fixed B i i := by
    ext v
    exact ⟨fun h a d ai di _ _ => h a d ai di,fun h a d ai di => h a d ai di ai di⟩
  rw [e]

end CatLib.Frobenius.External.Chord.Defect
