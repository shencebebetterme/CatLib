/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:18:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PermutationGauss
public import CatLib.FusionCategory.Frobenius.SpecialFiber
public import CatLib.FusionCategory.Frobenius.ConnectedReduction

/-! # Reduction of the entire deck group of a connected refinement -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open ColoredBraid Sphere
variable {m : ℕ} {B G : Type} [CommRing B] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {O S' : Subring R} [Algebra B ℂ]
    {H : Subgroup (Equiv.Perm (Fin n))} {J : Subgroup (RingAut S')}
    {P : Realized m e v ρ O S'} (A : Labels P H J)
variable {ι : Type*} {D : Type} [Group D] {w : Fin n → ι} [IsDomain R]
    {p : ℕ} {lab : Labels P (colorPerm w) J} {pos : 0 < m}
    {f : stabilizer w →* D}

namespace Refinement

variable (M : Refinement p lab pos f)

open Mixed IsLocalRing
variable {M} {N : Type} [Field N] [Algebra ℂ N] (F : FieldData M N)

theorem FieldData.fixed_ordered (g : M.U) (h : ∀ i, F.φ g (F.z i) = F.z i) :
    g ∈ M.ordered := by
  obtain ⟨s,t⟩ := lab.acts (M.a g)
  have r (i) : s.val i = i := F.independent.injective (by
    rw [← F.layer_var,← t,← F.layer_action,F.layer_var,h])
  intro u
  apply Subtype.ext
  funext i
  let _ := scalarTower P.params P.layer.le
  have a := M.equivariant g u (P.var i)
  rw [t,r] at a
  exact a

variable {V : ValuationSubring ℂ} {W : ValuationSubring N} {a : Form n → Nˣ}
    [Infinite (ResidueField V)] [IsAlgClosed K]

theorem FieldData.reduce (T : Tame V W F.orderedAction F.z a m) (cof : Cofinal V)
    (e : ResidueField V ≃+* k) (ind : AlgebraicIndependent k x) :
    Nonempty (SpecialFiber V W k x (colorPerm w) M.ordered F.φ F.z) := by
  have s := T.stable cof
  have t : Stable F.φ W.toSubring := by
    apply stable_extended F.galois T.gauss s (fun a g => F.constants g a)
    intro g
    obtain ⟨u,h⟩ := F.acts g
    exact ⟨u.val,funext h⟩
  obtain ⟨q,c,v⟩ := T.gauss.embed F.galois s e ind
  exact ⟨T.gauss,t,F.galois,T.vertical,F.constants,F.acts,F.all,F.fixed_ordered,
    e,q,c,v,ind.injective⟩

end Refinement

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
