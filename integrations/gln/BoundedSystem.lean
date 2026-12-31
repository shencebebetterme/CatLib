/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:42:24 +08:00
-/
import integrations.gln.LineSpecialization

/-! # Bounded quotients of all curve companions at one precision -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Set Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace TameLine
open External.Companion.Affine External.Companion.Affine.NormalExtension
variable {J k V : Type} [Field k] [Finite k] [Finite J] {A : ProfiniteGrp.{0}}
    {M : NormalExtension (MvPolynomial J k)} {π : M.G →* A} {D : MvPolynomial J k}
    {t p ℓ r n : ℕ} [Fact t.Prime] [CharP k t] [Fact p.Prime] [Fact ℓ.Prime]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
    {ρ : Representation ℂ A V} {S : Set (PadicAlgCl ℓ)} {δ : ℝ}

structure System (t : ℕ) [Fact t.Prime] [CharP k t] (D : MvPolynomial J k) (π : M.G →* A)
    (κ : ℂ ≃+* PadicAlgCl p) (ι : ℂ ≃+* PadicAlgCl ℓ)
    (ρ : Representation ℂ A V) (S : Set (PadicAlgCl ℓ)) (r : ℕ) : Prop where
  cont : Continuous π
  un : M.Unramified D π
  padic : PlaceContinuous κ.toRingHom ρ
  hp : p ≠ t
  hl : ℓ ≠ t
  pos : 0 < r
  away : ¬t ∣ r
  orders : M.CurveOrders D (ρ.asGroupHom.comp π) r
  closed : IsClosed S
  bounded : TotallyBounded S
  valid : ∀ d g, M.Occurs D t d g → Controlled ι.toRingHom S ρ (π g)⁻¹

variable (V) in
def Index (ι : ℂ ≃+* PadicAlgCl ℓ) (S : Set (PadicAlgCl ℓ)) (δ : ℝ) (n : ℕ) : Prop :=
  ∀ {P : Type} [Group P] [TopologicalSpace P] [CompactSpace P] [IsTopologicalGroup P]
    (τ : Representation ℂ P V), PlaceContinuous ι.toRingHom τ →
    (∀ x, ι (character τ x) ∈ S) → ∃ N : OpenNormalSubgroup P,
      Nat.card (P ⧸ N.toSubgroup) ≤ n ∧ (∀ x, τ x = 1 → x ∈ N) ∧
      ∀ x y, QuotientGroup.mk' N.toSubgroup x = QuotientGroup.mk' N.toSubgroup y →
        dist (ι (character τ x)) (ι (character τ y)) ≤ δ

theorem index_exists (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ι : ℂ ≃+* PadicAlgCl ℓ) (b : TotallyBounded S) (pos : 0 < δ) :
    ∃ n, Index V ι S δ n := by
  obtain ⟨n,h⟩ := trace_stabilizers V ι.toRingHom b pos
  refine ⟨n,?_⟩
  intro P _ _ _ _ τ c m
  obtain ⟨N,l,e⟩ := h τ c m
  refine ⟨N,l,fun x k => (e x).mpr fun y => ?_,fun x y eq => ?_⟩
  · rw [character,character,map_mul τ,k,one_mul,dist_self]
    exact pos.le
  have a : x*y⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp
    (by change QuotientGroup.mk' N.toSubgroup (x*y⁻¹) = 1; rw [map_mul,map_inv,eq,mul_inv_cancel])
  simpa only [inv_mul_cancel_right] using! (e _).mp a y

namespace System
variable (T : System t D π κ ι ρ S r) {F L : Type} [Field F] [Field L]
    [Finite F] [CharP F t] [Algebra F L] {x : MvPolynomial J k →+* L}

include T in
theorem companion (global : B.IsFunField F L) (nz : x D ≠ 0)
    (C : Specialization π x (Cl L)) :
    ∃ τ : Representation ℂ (GK L) V, PlaceContinuous ι.toRingHom τ ∧
      (∀ g, ι (character τ g) ∈ S) ∧
      (∀ v, ∀ g ∈ (places F L).inertia v, τ (g^r) = 1) ∧
      ∀ v, CurveMap.Good D x v → (∀ g ∈ (places F L).inertia v, τ g = 1) ∧
        ∀ g ∈ (places F L).frobenius v, (ρ (C.map g)).charpoly = (τ g).charpoly := by
  let bad := (eventually_cofinite.mp (CurveMap.good_cofinite global nz)).toFinset
  have ok (v) (hv : v ∉ bad) : CurveMap.Good D x v :=
    of_not_not (fun m => hv (Set.Finite.mem_toFinset _ |>.mpr m))
  have inert (v) (hv : CurveMap.Good D x v) g (m : g ∈ (places F L).inertia v) :
      pull ρ C.map g = 1 := by
    change ρ (C.map g) = 1
    rw [CurveMap.unramified C T.un hv g m,map_one]
  have bd v g (m : g ∈ (places F L).inertia v) : pull ρ C.map (g^r) = 1 :=
    congrArg Units.val (CurveMap.orders C global nz T.orders v g m)
  obtain ⟨f,_⟩ := map_constants (x.comp MvPolynomial.C) global.2.2
  obtain ⟨d,sz⟩ := relative_degree f
  have prop v (hv : v ∉ bad) g (hg : g ∈ (places F L).frobenius v) :
      Controlled ι.toRingHom S ρ (C.map g) := by
    obtain ⟨W,e,u,fr,rfl⟩ := hg
    obtain ⟨a,z,y,q⟩ := CurveMap.occurs (t := t) C global sz (ok v hv) e fr
    rw [map_inv,← q]
    exact T.valid _ _ y
  obtain ⟨τ,c,tb,h,pol⟩ := controlled_companion global (Line.nonzero T.hp) (Line.nonzero T.hl)
    (T.padic.comp C.cont) bad (fun v m => inert v (ok v m)) T.closed
    (ι := ι) (fun v m g hg => ⟨(prop v m g hg).pure,(prop v m g hg).unit,(prop v m g hg).trace⟩)
    T.pos (fun v _ => bd v)
  exact ⟨τ,c,tb,fun v g hg => h v _ (inertia_pow hg _) (bd v g hg), fun v hv =>
    ⟨fun g m => h v g m (inert _ hv g m),pol _ (inert _ hv)⟩⟩

end System

end TameLine
end CatLib.Frobenius.Gln
