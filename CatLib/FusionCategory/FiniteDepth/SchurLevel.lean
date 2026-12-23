/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:31:03 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.SchurIdempotents
public import CatLib.FusionCategory.FiniteDepth.Stabilization

/-! # Constructing a finite-depth system at a single semisimple level -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteDepth
open CategoryTheory Category MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {k : Type} [Field k] {C : Type*} [Category.{0} C] [Preadditive C] [Linear k C]
    {Y : C}

/-- One representative from each simple block of End(Y). -/
structure Level (k : Type) [Field k] {C : Type*} [Category.{0} C] [Preadditive C] [Linear k C]
    (Y : C) where
  n : ℕ
  obj : Fin n → C
  retract (i) : Retract (obj i) Y
  scalar (i) : Function.Bijective (algebraMap k (End (obj i)))
  orthogonal {i j} (h : i ≠ j) (f : obj i ⟶ obj j) : f = 0
  resolves : Resolves obj Y

namespace Level
variable (s : SchurIdempotents k (End Y)) (J : Fin s.n → C)
    (r : ∀ i, Retract (J i) Y) (p : ∀ i, (r i).r ≫ (r i).i = (s.p i).asHom)

include p in
/-- The matrix-block projection acts identically on its own summand. -/
theorem compress (i : Fin s.n) :
    (r i).i ≫ (s.p i).asHom ≫ (r i).r = 𝟙 (J i) := by
  rw [← p,assoc,(r i).retract_assoc,(r i).retract]

include p in
theorem sandwich {i j : Fin s.n} (f : J i ⟶ J j) :
    (r i).i ≫ (s.p j * End.of ((r i).r ≫ f ≫ (r j).i) * s.p i).asHom ≫ (r j).r = f := by
  change (r i).i ≫ ((s.p i).asHom ≫ (((r i).r ≫ f ≫ (r j).i) ≫ (s.p j).asHom)) ≫ (r j).r = f
  simp only [← p,assoc,Retract.retract_assoc,Retract.retract,comp_id]

def ofCorners : Level k Y where
  n := s.n
  obj := J
  retract := r
  scalar i := by
    let : Nontrivial (End (J i)) := by
      refine ⟨1,0,fun e => s.nz i (End.ext ?_)⟩
      have z : 𝟙 (J i) = 0 := congrArg End.asHom e
      rw [← p,← comp_id (r i).r,z,comp_zero,zero_comp]
      rfl
    refine ⟨RingHom.injective _, fun f => ?_⟩
    obtain ⟨c,h⟩ := s.scalar i (End.of ((r i).r ≫ f.asHom ≫ (r i).i))
    refine ⟨c,End.ext ?_⟩
    have w := sandwich s J r p f.asHom
    rw [h,End.smul_asHom,Linear.smul_comp,Linear.comp_smul,compress s J r p] at w
    rw [Algebra.algebraMap_eq_smul_one]
    exact w
  orthogonal {i j} h f := by
    have w := sandwich s J r p f
    rw [s.orth (Ne.symm h),End.zero_asHom,zero_comp,comp_zero] at w
    exact w.symm
  resolves := by
    obtain ⟨ι,_,a,u,v,h⟩ := s.full
    refine ⟨ι,inferInstance,a,fun i => (v i).asHom ≫ (r (a i)).r,
      fun i => (r (a i)).i ≫ (u i).asHom,?_⟩
    have w := congrArg End.asHom h
    simp only [End.sum_asHom,End.mul_asHom,End.one_asHom,← p,assoc] at w
    simpa only [assoc] using w

variable (k Y) in
theorem exists_of_semisimple [IsIdempotentComplete C] [IsAlgClosed k]
    [FiniteDimensional k (End Y)] [IsSemisimpleRing (End Y)] : Nonempty (Level k Y) := by
  obtain ⟨s⟩ := SchurIdempotents.exists_of_semisimple k (End Y)
  choose J i q h p using fun j => IsIdempotentComplete.idempotents_split Y (s.p j).asHom
    (congrArg End.asHom (s.idem j))
  exact ⟨ofCorners s J (fun j => ⟨i j,q j,h j⟩) p⟩

end Level

variable [MonoidalCategory C] [MonoidalPreadditive C] {X : C}

/-- The full projection supplies resolutions of every power, using only
the simple blocks at the earlier level. -/
def Level.system (r : Retract (𝟙_ C) X) {n : ℕ}
    (d : Level k (tensorPowerObject X n)) (h : Full (stepProjection r n)) :
    System k (Fin d.n) X where
  obj := d.obj
  occurs i := ⟨n,⟨d.retract i⟩⟩
  scalar := d.scalar
  orthogonal := d.orthogonal
  powers m := ((covers_all r h m).resolve d.resolves).fin

end CatLib.FiniteDepth
