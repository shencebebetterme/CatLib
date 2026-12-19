/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:25:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSeparation
public import CatLib.FusionCategory.Frobenius.PacketFrameBound

/-! # Comparing the separating vector test with dimension tests -/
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

local notation "T" => bothEnds (S := S) n r

theorem span_mem (L : Submodule ℂ (commutant B p q)) (f : L)
    {u : B} (mem : u ∈ frames B p q) : f.val.val u ∈ frameSpan B p q L :=
  (le_sup_of_le_right (le_iSup (fun g : L => (frames B p q).map g.val.val) f) :
    (frames B p q).map f.val.val ≤ frameSpan B p q L) ⟨u,mem,rfl⟩

theorem span_le_tail (ok : S ⊆ Finset.Icc 1 n) (pq : Gap p q) (first : ∀ i : S, p ≤ i)
    (A : Set (S × S)) : frameSpan B p q (tailMaps B p q A) ≤ tailValues B p q A := by
  refine sup_le (global_tail ok pq first A) (iSup_le fun f => ?_)
  rintro _ ⟨u,mem,rfl⟩
  rw [tailValues,Submodule.mem_inf]
  refine ⟨push_value (M := fun i => B.ρ (D i)) f.val (frames_local B mem),?_⟩
  simp only [Submodule.mem_iInf,Submodule.mem_comap]
  intro a d qa ad h
  obtain ⟨v,g⟩ := mem
  have inv : B.ρ (T a d)⁻¹ u = u := by
    calc
      _ = B.ρ (T a d)⁻¹ (B.ρ (T a d) u) := congrArg _ (g.tail a d qa ad).symm
      _ = u := by rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl
  change B.ρ (T a d)⁻¹ (f.val.val u) - f.val.val u ∈ allValues B p q
  rw [← f.property a d qa ad h,inv,sub_self]
  exact Submodule.zero_mem _

private theorem pair_bound {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    {F : (X × Y) →ₗ[ℂ] Z} (inj : Function.Injective F) :
    finrank ℂ X + finrank ℂ Y ≤ finrank ℂ Z := by
  simpa only [finrank_prod] using LinearMap.finrank_le_finrank_of_injective inj

variable [FiniteDimensional ℂ B]

theorem Separates.bound {u : B} (sep : Separates B p q u) (mem : u ∈ frames B p q)
    (L : Submodule ℂ (commutant B p q)) :
    finrank ℂ L + finrank ℂ (allValues B p q) ≤ finrank ℂ (frameSpan B p q L) := by
  let C := allValues B p q
  let F : (↥L × ↥C) →ₗ[ℂ] B := {
    toFun t := t.1.val.val u - t.2.val
    map_add' t v := by simp [add_sub_add_comm]
    map_smul' a t := by simp [smul_sub] }
  have land (t) : F t ∈ frameSpan B p q L :=
    Submodule.sub_mem _ (span_mem B L t.1 mem)
      ((le_sup_left : C ≤ frameSpan B p q L) t.2.property)
  have inj : Function.Injective (F.codRestrict _ land) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨f,t⟩ h
    have e : f.val.val u = t.val := sub_eq_zero.mp (congrArg Subtype.val h)
    have z : f = 0 := Subtype.ext (sep f.val (e.symm ▸ t.property))
    subst f
    exact Prod.ext rfl (Subtype.ext e.symm)
  exact pair_bound (X := ↥L) (Y := ↥C) inj

theorem HasFrames.enough (h : HasFrames B) : EnoughFrames B := by
  intro a d e ad de start L
  obtain ⟨u,mem,sep⟩ := h a d e ad de start
  exact Separates.bound B sep mem L

theorem EnoughFrames.tail (ok : S ⊆ Finset.Icc 1 n) (h : EnoughFrames B) : EnoughTail B := by
  intro a d e ad de start A
  exact (h a d e ad de start _).trans (Submodule.finrank_mono (span_le_tail B ok ad start A))

end CatLib.Frobenius.External.Chord.PacketTest
