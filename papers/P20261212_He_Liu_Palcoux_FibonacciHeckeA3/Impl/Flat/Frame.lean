/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.Coordinates
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Connection
public import CatLib.FusionCategory.Connection.Coordinates
public import CatLib.FusionCategory.Connection.Regular

/-! # Tensor bases on the regular component of the connection -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Flat
open CategoryTheory MonoidalCategory CatLib.Connection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

/-- Indexing of the paths from the marked vertex back to itself. -/
structure Layout (N : Network) (t : Label) {n : ℕ} [NeZero n]
    (slot : Fin (N.d t t) → Fin (N.d t t) → Fin n) where
  a : Fin (N.d 0 t)
  b : Fin (N.d t 0)
  only : ∀ k, 0 < N.d 0 k → k = t
  back : ∀ k, 0 < N.d k 0 → k = t
  src : ∀ i, i = a
  ret : ∀ i, i = b
  paths : Fin n ≃ Pair N.d N.d t t
  zero : paths 0 = ⟨0,b,a⟩
  via : ∀ i k, paths (slot i k) = ⟨t,i,k⟩

namespace Layout
variable {A C : Type*} [Category* A] [FusionCategory ℂ A]
    [Category* C] [Preadditive C] [Linear ℂ C]
    {V : Label → C} {X G : C ⥤ C} [X.Additive] {χ : G ⋙ X ≅ X ⋙ G}
    {U : A} {N : Network} {t : Label} {n : ℕ} [NeZero n]
    {slot : Fin (N.d t t) → Fin (N.d t t) → Fin n}
    (l : Layout N t slot) (s : Connection.Basis ℂ V)
    (h : Connection.Horizontal V X N.d) (r : Connection.Regular ℂ χ (V 0) U)

def scalar : Fin (N.d t t) ≃ Pair N.d N.d t 0 :=
  Equiv.ofBijective (fun i => ⟨t,i,l.b⟩) (by
    constructor
    · intro i j e
      exact Fin.ext (congrArg (fun p : Pair N.d N.d t 0 => p.2.1.val) e)
    rintro ⟨k,i,j⟩
    obtain rfl := l.back k j.pos
    exact ⟨i,by rw [l.ret j]⟩)

def order {J K : Type*} (e : J ≃ K) : (K → ℂ) ≃ₗ[ℂ] J → ℂ where
  toFun f j := f (e j)
  invFun f k := f (e.symm k)
  left_inv f := by ext; simp
  right_inv f := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev start := h.start 0 t l.a l.only l.src
abbrev cap := h.single s t 0 l.b l.ret ≪≫ₗ (r.cap (l.start h)).symm
abbrev two := r.two (l.start h) ≪≫ₗ h.edges s t t
abbrev out := r.three (l.start h) ≪≫ₗ h.pairs s t t ≪≫ₗ order l.paths
abbrev unit := r.unit (l.start h) ≪≫ₗ h.pairs s t 0 ≪≫ₗ order l.scalar

omit [X.Additive] in
theorem eval_cap : r.cap (l.start h) (l.cap s h r 1) = h.out t 0 l.b := by
  rw [cap,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,h.single_one]

omit [X.Additive] in
theorem eval_v (i : Fin (N.d t t)) :
    r.two (l.start h) (Module.Basis.ofEquivFun (l.two s h r) i) = h.out t t i := by
  apply (h.edges s t t).injective
  change l.two s h r (Module.Basis.ofEquivFun _ i) = _
  rw [Module.Basis.coe_ofEquivFun,LinearEquiv.apply_symm_apply]
  ext j
  rw [Pi.single_apply,h.edges_out]
  simp [eq_comm]

theorem eval_path {J : Type*} [Fintype J] [DecidableEq J] {z : Label} {D : A}
    (f : (((U ⊗ U) ⊗ U) ⟶ D) ≃ₗ[ℂ] (X.obj (X.obj (V t)) ⟶ V z))
    (e : J ≃ Pair N.d N.d t z) (i : J) :
    f (Module.Basis.ofEquivFun (f ≪≫ₗ h.pairs s t z ≪≫ₗ order e) i) = h.joinOut h t z (e i) := by
  let M := h.pairs s t z ≪≫ₗ order e
  apply M.injective
  change (f ≪≫ₗ M) (Module.Basis.ofEquivFun (f ≪≫ₗ M) i) = _
  rw [Module.Basis.coe_ofEquivFun,LinearEquiv.apply_symm_apply]
  ext j
  change (Pi.single i (1 : ℂ) : J → ℂ) j = h.pairs s t z _ (e j)
  rw [Pi.single_apply,h.pairs_out]
  simp [eq_comm]

def frame : PathFrame U slot where
  cap := l.cap s h r
  v := Module.Basis.ofEquivFun (l.two s h r)
  w := Module.Basis.ofEquivFun (l.unit s h r)
  z := Module.Basis.ofEquivFun (l.out s h r)
  unit i := by
    apply (r.unit (l.start h)).injective
    rw [unit,eval_path s h,Regular.unit,r.left _ (r.top (l.start h))]
    change X.map (r.two _ _) ≫ r.cap _ _ = _
    rw [l.eval_cap,l.eval_v]
    rfl
  first := by
    apply (r.three (l.start h)).injective
    rw [out,eval_path s h,r.leftCap,l.eval_cap,l.zero]
    rfl
  tree i k := by
    apply (r.three (l.start h)).injective
    rw [out,eval_path s h,Regular.three,r.left _ (r.top (l.start h))]
    change X.map (r.two _ _) ≫ r.two _ _ = _
    rw [l.eval_v,l.eval_v,l.via]
    rfl

end Layout
end CatLib.MoritaClassification.Flat
