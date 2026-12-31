/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:13:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ConnectedCoverings

/-! # Realizing a finite quotient over a prescribed connected covering -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Travel

open Topology MulOpposite PathGeometry
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → pathClass

variable {X Y Z G H D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [Group G] [Group H] [Group D] {x : X}

variable {q : Y → X} [MulAction G Y] (C : IsQuotientCoveringMap q G) (y : q ⁻¹' {x})
    (π : G →* D) (T : Reading X D)

theorem record_one {p : Path x x} {g : G} (h : Moves C p g)
    {m : ℕ} (e : walk (record C π) p ^ m = 1) : π g ^ m = 1 := by
  obtain ⟨w,u⟩ := h
  obtain ⟨a,b⟩ := C.exists_toPermFiber_eq w (pick C x)
  have t : C.fundamentalGroupToMulOpposite w (FundamentalGroup.fromPath (pathClass p)) = op g :=
    C.fundamentalGroupToMulOpposite_apply_eq_iff.mpr (congrArg Subtype.val u.symm)
  change π (Transport.loops C (pick C x) (op (FundamentalGroup.fromPath (pathClass p)))) ^ m = 1 at e
  rw [← b] at e
  simpa only [Transport.loops,MonoidHom.coe_mk,OneHom.coe_mk,unop_op,
    C.fundamentalGroupToMulOpposite_toPermFiber,t,map_mul,map_inv,conj_pow,
    mul_inv_eq_one,mul_eq_left] using e

theorem compare_power [PathConnectedSpace X]
    (h : π.comp (Transport.loops C y) = read T x)
    {b : X} {p : Path b b} {g : G} (a : Moves C p g)
    {m : ℕ} (e : walk T p ^ m = 1) : π g ^ m = 1 := by
  apply record_one C π a
  let r := PathConnectedSpace.somePath x b
  let l := (r.trans p).trans r.symm
  have ew : walk T l ^ m = 1 := by
    unfold l
    rw [walk_trans,walk_trans,walk_symm,conj_pow,e,mul_one,mul_inv_cancel]
  change read T x (op (FundamentalGroup.fromPath (pathClass l))) ^ m = 1 at ew
  rw [← h] at ew
  have w := record_power C π (loop_moves C l y) ew
  change walk (record C π) l ^ m = 1 at w
  simpa only [l,walk_trans,walk_symm,conj_pow,mul_inv_eq_one,mul_eq_left] using w

variable {α : Type} [Group α]

theorem kernel_order (a : α →* G) (d : α →* D) :
    Nat.card ((MonoidHom.fst G D).comp (a.prod d).range.subtype).ker ∣
      Nat.card (a.ker.map d) := by
  let F := a.prod d
  let K := ((MonoidHom.fst G D).comp F.range.subtype).ker
  let t : K →* D := (MonoidHom.snd _ _).comp (F.range.subtype.comp K.subtype)
  have mem (u : K) : t u ∈ a.ker.map d := by
    obtain ⟨⟨_,b,rfl⟩,h⟩ := u
    exact ⟨b,h,rfl⟩
  apply Subgroup.card_dvd_of_injective (t.codRestrict _ mem)
  intro u v e
  exact Subtype.ext (Subtype.ext (Prod.ext
    ((show u.val.val.1 = 1 from u.property).trans (Eq.symm v.property)) (congrArg Subtype.val e)))

/-- A map of connected regular covers with prescribed monodromy in D.
The new group need not be a direct product. -/
structure Joint (p : ℕ) (C : IsQuotientCoveringMap q G) (T : Reading X D)
    {r : Z → X} [MulAction H Z] (B : IsQuotientCoveringMap r H)
    (a : H →* G) (d : H →* D) (F : C(Z,Y)) : Prop where
  onto : Surjective a
  image : Surjective d
  faithful : Injective (a.prod d)
  prime : ¬p ∣ Nat.card a.ker
  over : q ∘ F = r
  act : ∀ (h : H) (z : Z), F (h • z) = a h • F z
  orders : ∀ {b : X} {γ : Path b b} {h : H}, Moves B γ h →
    ∀ {m : ℕ}, walk T γ ^ m = 1 → d h ^ m = 1

theorem joint [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [PathConnectedSpace Y] [Finite G] [Finite D]
    (l : SemilocallySimplyConnected X)
    (sur : Surjective (read T x)) {p : ℕ}
    (prime : ¬p ∣ Nat.card ((Transport.loops C y).ker.map (read T x))) :
    ∃ (Z H : Type) (_ : TopologicalSpace Z) (_ : Group H) (_ : Finite H)
      (_ : PathConnectedSpace Z) (_ : MulAction H Z) (r : Z → X)
      (B : IsQuotientCoveringMap r H) (a : H →* G) (d : H →* D) (F : C(Z,Y)),
        Joint p C T B a d F := by
  let Ψ := (Transport.loops C y).prod (read T x)
  let a := (MonoidHom.fst _ _).comp Ψ.range.subtype
  let d := (MonoidHom.snd _ _).comp Ψ.range.subtype
  obtain ⟨Z,_,_,r,B,z,pc,E⟩ := realize l Ψ.rangeRestrict Ψ.rangeRestrict_surjective
  have eq : a.comp (Transport.loops B z) = Transport.loops C y := by rw [E]; rfl
  have eq' : d.comp (Transport.loops B z) = read T x := by rw [E]; rfl
  obtain ⟨F,_,e,c⟩ := lift_action B z C y a eq
  exact ⟨Z,Ψ.range,_,_,inferInstance,pc,_,r,B,a,d,F,
    Surjective.of_comp (eq ▸ Transport.onto C y : Surjective (a.comp (Transport.loops B z))),
    Surjective.of_comp (eq' ▸ sur : Surjective (d.comp (Transport.loops B z))),
    fun _ _ h => Subtype.ext h,
    fun m => prime (m.trans (kernel_order _ _)),e,c,
    fun w _ h => compare_power B z d T eq' w h⟩

end Travel

end CatLib.Frobenius.External.Companion.Specialization
