/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:26:33 +08:00
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.Tactic.Group

/-! # Closed double-coset supports

Gelaki–Naidu, arXiv:0709.4326, Lemma 3.6. The arguments on double cosets
only use which products occur. We work directly with these supports.
-/

@[expose] public section
noncomputable section
namespace CatLib.DoubleCosetSupport
open DoubleCoset
variable {G : Type*} [Group G] (H : Subgroup G)
local notation "q" => DoubleCoset.mk H H

/-- The homogeneous labels H ∖ G / H. -/
abbrev Label := DoubleCoset.Quotient (H : Set G) H

/-- An output label occurs if it is represented by a product of representatives. -/
def Occurs (a b c : Label H) : Prop :=
  ∃ x y : G, q x = a ∧ q y = b ∧ q (x * y) = c

/-- The support of a based subring, closed under all choices of representatives. -/
structure Closed where
  carrier : Set (Label H)
  unit : q 1 ∈ carrier
  inv : ∀ x : G, q x ∈ carrier → q x⁻¹ ∈ carrier
  mul : ∀ x y : G, q x ∈ carrier → q y ∈ carrier → q (x*y) ∈ carrier

instance : SetLike (Closed H) (Label H) where
  coe S := S.carrier
  coe_injective := by rintro ⟨s,_,_,_⟩ ⟨t,_,_,_⟩ rfl; rfl

instance : PartialOrder (Closed H) := .ofSetLike (Closed H)

variable {H}
theorem Closed.product {S : Closed H} {a b c : Label H} (ha : a ∈ S) (hb : b ∈ S)
    (hc : Occurs H a b c) : c ∈ S := by
  obtain ⟨x,y,rfl,rfl,rfl⟩ := hc
  exact S.mul x y ha hb

theorem unit_iff {x : G} : q x = q 1 ↔ x ∈ H := by
  rw [eq_comm, DoubleCoset.eq]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact H.mul_mem (H.mul_mem ha H.one_mem) hb
  exact fun hx => ⟨x,hx,1,H.one_mem,by simp⟩

/-- Union of all double cosets in the support. -/
def Closed.subgroup (S : Closed H) : Subgroup G where
  carrier := {x | q x ∈ S}
  one_mem' := S.unit
  inv_mem' := S.inv _
  mul_mem' := S.mul _ _

@[simp] theorem Closed.mem_subgroup (S : Closed H) (x : G) :
    x ∈ S.subgroup ↔ q x ∈ S := Iff.rfl

theorem Closed.le_subgroup (S : Closed H) : H ≤ S.subgroup := by
  intro x hx
  rw [Closed.mem_subgroup, unit_iff.mpr hx]
  exact S.unit

variable (H)

/-- All double cosets meeting a given intermediate subgroup. -/
def ofSubgroup (K : Subgroup G) (h : H ≤ K) : Closed H where
  carrier := q '' (K : Set G)
  unit := ⟨1,K.one_mem,rfl⟩
  inv := by
    rintro x ⟨a,ha,e⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := DoubleCoset.eq.mp e
    exact ⟨a⁻¹,K.inv_mem ha,DoubleCoset.eq.mpr ⟨v⁻¹,H.inv_mem hv,u⁻¹,H.inv_mem hu,by group⟩⟩
  mul := by
    rintro x y ⟨a,ha,e⟩ ⟨b,hb,f⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := DoubleCoset.eq.mp e
    obtain ⟨w,hw,z,hz,rfl⟩ := DoubleCoset.eq.mp f
    exact ⟨a * (v*w) * b,K.mul_mem (K.mul_mem ha (h (H.mul_mem hv hw))) hb,
      DoubleCoset.eq.mpr ⟨u,hu,z,hz,by group⟩⟩

variable {H}

@[simp] theorem mem_ofSubgroup {K : Subgroup G} (h : H ≤ K) (x : G) :
    q x ∈ ofSubgroup H K h ↔ x ∈ K := by
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := DoubleCoset.eq.mp e
    exact K.mul_mem (K.mul_mem (h hu) ha) (h hv)
  exact fun hx => ⟨x,hx,rfl⟩

/-- Gelaki–Naidu, Lemma 3.6, as an order isomorphism for arbitrary groups. -/
def correspondence (H : Subgroup G) : Closed H ≃o Set.Ici H where
  toFun S := ⟨S.subgroup,S.le_subgroup⟩
  invFun K := ofSubgroup H K.val K.property
  left_inv S := by
    apply SetLike.ext
    intro a
    rw [← out_eq' a]
    exact mem_ofSubgroup S.le_subgroup _
  right_inv K := Subtype.ext (Subgroup.ext fun x => mem_ofSubgroup K.property x)
  map_rel_iff' := by
    intro S T
    change S.subgroup ≤ T.subgroup ↔ S ≤ T
    refine ⟨fun h ⦃a⦄ ha => ?_,fun h ⦃x⦄ hx => h hx⟩
    rw [← out_eq' a] at ha ⊢
    exact h (show a.out ∈ S.subgroup from ha)

end CatLib.DoubleCosetSupport
