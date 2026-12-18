/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:19:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SuffixImage

/-! # Adding two packets to a fixed-space estimate -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open ArtinBraid Disk Disk.Intervals Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
variable {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "F" => delta (homogeneous β)
open ArcIndex

local notation "T" => bothEnds (S := S) n r
local notation "K" => markKernel β

private theorem extension_last (ok : S ⊆ Finset.Icc 1 n)
    {x m y p q z : S} (b : Gap x m) (c : Gap m y) (yp : y < p) (e : Gap p q) (qz : q < z) :
    Extension n r y x z m p q := by
  have l := b.lt
  have u := c.lt
  have w := e.lt
  refine ⟨.inl e,u.ne,(l.trans u).ne,(by grind),by grind,?_,?_,?_⟩
  · intro i hi j hj
    have := b.out j
    have := c.out j
    unfold Separated
    grind
  · unfold Separated; grind
  intro H h hz
  have f (k : S) (hk : k = p ∨ k = q) : T y x * (T m k * (T m z)⁻¹) * (T y x)⁻¹ ∈ H := by
    have t : CyclicFive (T y x) (T m k) (T y z) (T x k) (T m z) := by
      rw [both_swap n r y x]
      exact sorted_five ok l u (by grind) (by grind)
    exact t.conjugate H (h _ _ (by grind) (by grind)) hz (h _ _ (by grind) (by grind))
      (h _ _ (by grind) (by grind))
  have h' := H.mul_mem (f p (.inl rfl)) (H.inv_mem (f q (.inr rfl)))
  exact (show (T y x * (T m p * (T m z)⁻¹) * (T y x)⁻¹) *
    (T y x * (T m q * (T m z)⁻¹) * (T y x)⁻¹)⁻¹ =
    T y x * packetStep n r p q m * (T y x)⁻¹ by unfold packetStep; group) ▸ h'

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

/-- Two independent classes in the kernel of the added twist.
The primitive for the entire suffix and the primitive omitting its
predecessor are independent modulo the previous fixed space. -/
theorem suffix_kernel {l a b c d z : S} (la : Gap l a) (ab : Gap a b)
    (bc : Gap b c) (cd : Gap c d) (dz : d < z) (last : ∀ i, i ≤ z) :
    finrank ℂ (K (suffix S (pos a))) + 2 ≤
      finrank ℂ ↥(K (suffix S (pos c)) ⊓ LinearMap.ker (F a c)) := by
  have h := la.lt
  have i := ab.lt
  have j := bc.lt
  have k := cd.lt
  have eq (u : S) : suffix S (pos u) = Set.Ici u := by
    ext v
    exact (ArcIndex.le _ _).symm
  rw [eq,eq]
  obtain ⟨t,ht⟩ := w.face_primitive (k.trans dz) ⟨d,k,dz⟩ ⟨b,.inl j⟩
  have no : (t,(1 : ℂ)) ∉ K (Set.Ici a) := by
    intro m
    apply w.fan_obstruction bc (u := (t,1)) (by simp)
    · intro u
      rcases le_total u c with g|g
      · exact ht _ _ (.inr (by grind))
      exact m u b (by grind) i.le
    intro u
    rcases le_total u c with g|g
    · exact ht _ _ (.inr (by grind))
    exact ht _ _ (.inl ⟨⟨g,last u⟩,by grind⟩)
  have sub : K (Set.Ici a) ≤ LinearMap.ker (F a c) :=
    fun _ m => m a c (le_refl a) (i.trans j).le
  rw [← inf_eq_left.mpr sub]
  refine w.grow_in (Set.Ici_subset_Ici.mpr (i.trans j).le)
    (extension_last w.ok la ab j cd dz) j.not_ge i.le (by grind) (i.trans j).le (by grind)
    ?_ (fun u v hu hv => ht u v (.inl ⟨⟨hu,last u⟩,⟨hv,last v⟩⟩)) no
    (ht _ _ (.inr (by grind))) (ht _ _ (.inr (by grind))) _
    (ht _ _ (.inr (by grind))) (w.support a c b i.ne.symm j.ne)
  rw [w.rules.symm]
  exact (w.short la ab).2

theorem suffix_step (size : 6 ≤ S.card) {k : ℕ} (lo : 3 ≤ k) (hi : k+3 ≤ S.card) :
    finrank ℂ (K (suffix S (k-2))) + k/2 + 2 ≤
      finrank ℂ (K (suffix S k)) := by
  let f := S.orderIsoOfFin rfl
  let l := f ⟨k-3,by omega⟩
  let a := f ⟨k-2,by omega⟩
  let b := f ⟨k-1,by omega⟩
  let c := f ⟨k,by omega⟩
  let d := f ⟨k+1,by omega⟩
  let z := f ⟨S.card-1,by omega⟩
  have hl : pos l = k-3 := congrArg Fin.val (f.symm_apply_apply _)
  have ha : pos a = k-2 := congrArg Fin.val (f.symm_apply_apply _)
  have hb : pos b = k-1 := congrArg Fin.val (f.symm_apply_apply _)
  have hc : pos c = k := congrArg Fin.val (f.symm_apply_apply _)
  have hd : pos d = k+1 := congrArg Fin.val (f.symm_apply_apply _)
  have hz : pos z = S.card-1 := congrArg Fin.val (f.symm_apply_apply _)
  have la : Gap l a := consecutive_pos (by omega)
  have ab : Gap a b := consecutive_pos (by omega)
  have bc : Gap b c := consecutive_pos (by omega)
  have cd : Gap c d := consecutive_pos (by omega)
  let U := K (suffix S k)
  let L := LinearMap.range (F a c) ⊓ U
  let W := U ⊓ LinearMap.ker (F a c)
  have rank : k/2 ≤ finrank ℂ L := w.suffix_image size ab bc hc.le (by omega)
  have bot : L ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨⟨u,rfl⟩,_⟩,_,fix⟩
    exact w.rules.square a c u fix
  have add := Submodule.finrank_sup_add_finrank_inf_eq L W
  rw [bot,finrank_bot] at add
  have sup := Submodule.finrank_mono (show L ⊔ W ≤ U from sup_le inf_le_right inf_le_left)
  have grow : finrank ℂ (K (suffix S (k-2))) + 2 ≤
      finrank ℂ W := by
    have t := w.suffix_kernel la ab bc cd ((ArcIndex.lt _ _).mpr (by omega))
      (fun i => (ArcIndex.le _ _).mpr (by have := below i; omega)) (z := z)
    rw [ha,hc] at t
    exact t
  change _ ≤ finrank ℂ U
  omega

end WindowWitness
end CatLib.Frobenius.External.Chord
