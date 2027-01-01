/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:08:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.GeometricShift
public import CatLib.FusionCategory.Frobenius.MarkedInertia.CyclotomicStep

/-! # Coefficient Frobenius on the ordered subgroup, up to a deck transformation
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open ColoredBraid Sphere ColoredCoordinates
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l K : Type} [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] (M : Detectors.Frame (colorConstants w l) K)
    (Y : RootFrame (colorExtension w l))

local notation "𝕜" => AlgebraicClosure l

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP l p]
    (T : PrimeAction (colorConstants w l) p)
    {φ : (colorChart w l).tameGroup p ≃ₜ* (colorChart w l).tameGroup p}

omit [IsAlgClosed K] in
theorem commutes_with_shift {G : K ≃+* K} (u : ∀ s, G (M.j s) = M.j (T.f s))
    (v : OpenChart.Pulls T (colorChart w l) φ) (g a : M.group Y)
    (t : ∀ z, a.val (G z) = G (g.val z)) : φ (tameDeck M Y p g) = tameDeck M Y p a := by
  let b := M.deck Y a
  let c := M.deck Y g
  have e : T.shift b.val = c.val := by
    let d : (colorConstants w l).degree.ker :=
      ⟨T.shift b.val,(T.shift_degree b.val).trans (show (colorConstants w l).degree b.val = 1 from b.2)⟩
    suffices d = c from congrArg Subtype.val this
    apply M.unique
    intro s
    apply G.injective
    change G (M.j (T.shift b.val • s)) = G (M.j ((M.deck Y g).val • s))
    rw [u,T.moves,M.acts,← u,t,M.acts]
  let X := colorChart w l
  have e' := v b.val (Detectors.geometric X b) (Detectors.geometric X c) rfl (by rw [e]; rfl)
  exact φ.symm_apply_eq.mp e' |>.symm

theorem ordered_step (count : n ≤ Nat.card l) (hn : (n:𝕜) ≠ 0)
    (v : OpenChart.Pulls T (colorChart w l) φ) :
    ∃ F : K ≃+* K, CoeffStep (M.x Y) (frobeniusEquiv 𝕜 p) F ∧
      ∀ g a : Gal(K/(M.field Y hn)), (∀ z, a (F z) = F (g z)) →
        IsConj (tameDeck M Y p (ordered (M.independent Y) hn a (colorPerm w)))
          (φ (tameDeck M Y p (ordered (M.independent Y) hn g (colorPerm w)))) := by
  obtain ⟨G,r⟩ := geometric_shift M Y T
  obtain ⟨s,c,h⟩ := Y.on_roots T
  obtain ⟨b,t⟩ := M.full Y count ⟨s,c⟩
  let F := G.trans b.val.symm.toRingEquiv
  refine ⟨F,⟨fun d => ?_,fun i => ?_⟩,fun g a e => ?_⟩
  · change b.val.symm (G (algebraMap 𝕜 K d)) = _
    rw [← M.constant,r,T.constant,M.constant,b.val.symm.commutes]
    rfl
  · apply b.val.injective
    change b.val (b.val.symm (G (M.j (Y.root i)))) = _
    rw [b.val.apply_symm_apply,r,← h,t]
    rfl
  let A := ordered (M.independent Y) hn a (colorPerm w)
  let B := ordered (M.independent Y) hn g (colorPerm w)
  have f := commutes_with_shift M Y T r v B (b*A*b⁻¹) fun z => by
    change b.val (a (b.val.symm (G z))) = G (g z)
    exact (congrArg b.val (e z)).trans (b.val.apply_symm_apply _)
  exact (tameDeck M Y p).map_isConj (isConj_iff.mpr ⟨b,rfl⟩ : IsConj A (b*A*b⁻¹)) |>.trans
    (f.symm ▸ IsConj.refl _)

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
