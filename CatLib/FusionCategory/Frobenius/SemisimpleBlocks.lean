/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:54:32 +08:00
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Basic.Complex.Basic

/-! # Detecting an eigenvalue on a simple constituent -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Constituent
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V}

/-- Choose an equivariant retraction onto the given subrepresentation. -/
theorem split (ss : ρ.IsSemisimpleRepresentation) (U : Subrepresentation ρ) :
    ∃ p : V →ₗ[ℂ] U.toSubmodule, (∀ u : U.toSubmodule, p u = u) ∧
      ∀ g v, p (ρ g v) = U.toRepresentation g (p v) := by
  obtain ⟨W,hw⟩ := exists_isCompl U
  have hc : IsCompl U.toSubmodule W.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hw.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hw.sup_eq_top)⟩
  let p := U.toSubmodule.projectionOnto W.toSubmodule hc
  refine ⟨p,Submodule.projectionOnto_apply_left hc,?_⟩
  intro g v
  have h : ρ g (v - (p v : V)) ∈ W.toSubmodule :=
    W.apply_mem_toSubmodule g (U.toSubmodule.sub_projection_mem hc v)
  have e : p (ρ g (v - (p v : V))) = 0 :=
    (Submodule.projectionOnto_apply_eq_zero_iff hc).mpr h
  rw [map_sub,map_sub,sub_eq_zero] at e
  exact e.trans (Submodule.projectionOnto_apply_left hc (U.toRepresentation g (p v)))

theorem irreducible_of_atom {U : Subrepresentation ρ} (h : IsAtom U) :
    U.toRepresentation.IsIrreducible := by
  have ne : (⊥ : Subrepresentation U.toRepresentation) ≠ ⊤ := by
    intro he
    apply h.1
    apply bot_unique
    intro x hx
    have hx' : (⟨x,hx⟩ : U.toSubmodule) ∈ (⊥ : Subrepresentation U.toRepresentation) := by
      rw [he]
      exact Submodule.mem_top
    exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val ((Submodule.mem_bot ℂ).mp hx'))
  refine { exists_pair_ne := ⟨_,_,ne⟩, eq_bot_or_eq_top := ?_ }
  intro W
  let L : Subrepresentation ρ := {
    toSubmodule := W.toSubmodule.map U.toSubmodule.subtype
    apply_mem_toSubmodule := by
      rintro g _ ⟨x,hx,rfl⟩
      exact ⟨U.toRepresentation g x,W.apply_mem_toSubmodule _ hx,rfl⟩ }
  have le : L ≤ U := by rintro v ⟨x,_,rfl⟩; exact x.2
  rcases le.eq_or_lt with e|e
  · right
    apply top_unique
    intro x _
    have hx : x.val ∈ L := e.symm ▸ x.property
    obtain ⟨y,hy,he⟩ := hx
    exact (show y = x from Subtype.ext he) ▸ hy
  · left
    apply bot_unique
    intro x hx
    have hx' : x.val ∈ L := ⟨x,hx,rfl⟩
    rw [h.2 L e] at hx'
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext ((Submodule.mem_bot ℂ).mp hx'))

variable [FiniteDimensional ℂ V]

theorem eigenvalue_on_atom (ss : ρ.IsSemisimpleRepresentation) {g : G} {x : ℂ}
    (hx : End.HasEigenvalue (ρ g) x) :
    ∃ U : Subrepresentation ρ, IsAtom U ∧ End.HasEigenvalue (U.toRepresentation g) x := by
  let P (U : Subrepresentation ρ) := ∃ v ∈ U, End.HasEigenvector (ρ g) x v
  have hex : ∃ n, ∃ U : Subrepresentation ρ, finrank ℂ U.toSubmodule = n ∧ P U := by
    obtain ⟨v,hv⟩ := hx.exists_hasEigenvector
    exact ⟨_,⊤,rfl,v,Submodule.mem_top,hv⟩
  obtain ⟨U,hU,v,hv,he,hn⟩ := Nat.find_spec hex
  have minimal {W : Subrepresentation ρ} (hW : W < U) : ¬ P W := by
    intro h
    have lt := Submodule.finrank_lt_finrank_of_lt (show W.toSubmodule < U.toSubmodule from hW)
    exact lt.not_ge (hU ▸ Nat.find_min' hex ⟨W,rfl,h⟩)
  refine ⟨U,⟨?_,?_⟩,End.hasEigenvalue_of_hasEigenvector (x := (⟨v,hv⟩ : U.toSubmodule))
    ⟨End.mem_eigenspace_iff.mpr (Subtype.ext (End.mem_eigenspace_iff.mp he)),
      fun hz => hn (congrArg Subtype.val hz)⟩⟩
  · intro hz
    rw [hz] at hv
    exact hn ((Submodule.mem_bot ℂ).mp hv)
  · intro W hw
    obtain ⟨p,hi,hp⟩ := split ss W
    have hz : p v = 0 := by
      by_contra nz
      apply minimal hw
      refine ⟨p v,(p v).property,End.mem_eigenspace_iff.mpr ?_,fun h => nz (Subtype.ext h)⟩
      exact congrArg Subtype.val ((hp g v).symm.trans (by
        rw [End.mem_eigenspace_iff.mp he,map_smul]))
    let K : Subrepresentation ρ := {
      toSubmodule := LinearMap.ker p
      apply_mem_toSubmodule := by
        intro a y hy
        change p (ρ a y) = 0
        rw [hp,show p y = 0 from hy,map_zero] }
    have le : U ≤ K := by
      by_contra h
      have hs : U ⊓ K < U :=
        lt_of_le_of_ne inf_le_left (fun e => h (inf_eq_left.mp e))
      exact minimal hs ⟨v,⟨hv,hz⟩,he,hn⟩
    apply bot_unique
    intro a ha
    have eq : p a = 0 := le (hw.le ha)
    exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val ((hi ⟨a,ha⟩).symm.trans eq))

end CatLib.Frobenius.Constituent
