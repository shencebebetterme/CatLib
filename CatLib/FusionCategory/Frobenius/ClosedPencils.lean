/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:52:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PencilOrders
public import CatLib.FusionCategory.Frobenius.OrderedRefinement

/-! # Closed lifts of transverse circles to the common covering -/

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

open scoped unitInterval

def Controlled (_M : Refinement p lab pos f) (hn : 0 < n) : Prop :=
  let _ := scalarTower P.params P.layer.le
  let _ := lab.scalar.action
  Orders hn w m (record (lab.covering pos) (MonoidHom.id J)) ∧ Orders hn w m (viewed f)

theorem lift_common {a : Space n} (γ : Path a a) :
    ∃ l : C(I,M.Z), ∃ g : M.ordered,
      M.base ∘ l = γ ∧ l 1 = g.val • l 0 ∧
      Moves M.cover (γ.map (forget _).continuous) g.val ∧
      (let _ := scalarTower P.params P.layer.le
       let _ := lab.scalar.action
       Moves (lab.covering pos) (γ.map (forget _).continuous) (M.a g.val)) := by
  obtain ⟨g,h⟩ : ∃ g, Moves M.ordered_cover γ g := ⟨_,loop_moves M.ordered_cover γ (pick M.ordered_cover a)⟩
  obtain ⟨l,z,y⟩ := h.lift
  let _ := scalarTower P.params P.layer.le
  let _ := lab.scalar.action
  refine ⟨l,g,z,y,from_lift _ l ?_ y,from_lift _ (M.proj.comp l) ?_ ?_⟩
  · funext t
    exact (M.projects _).symm.trans (congrArg (forget _) (congrFun z t))
  · funext t
    exact congrArg (forget _) (congrFun z t)
  change M.proj (l 1) = _ • M.proj (l 0)
  rw [y]
  exact M.joint.act _ _

variable {M} {hn : 0 < n}

theorem Controlled.closed (h : M.Controlled hn) {b : Fin (n+1) → Form n} {i} {d : Space n}
    {C : Pencil b i d} {r} (t : C.Tiny r) :
    ∃ l : C(I,M.Z), M.base ∘ l = travel (many (Pencil.path t) m) ∧ l 0 = l 1 := by
  let _ := scalarTower P.params P.layer.le
  let _ := lab.scalar.action
  obtain ⟨l,g,z,y,e1,e2⟩ := M.lift_common (travel (many (Pencil.path t) m))
  have a : M.a g.val = 1 := by
    simpa using record_one _ (MonoidHom.id J) e2 (m := 1) (by rw [pow_one]; exact h.1.pencil t)
  have d : M.d g.val = 1 := by
    simpa using M.joint.orders e1 (m := 1) (by rw [pow_one]; exact h.2.pencil t)
  have u : g.val = 1 := M.joint.faithful (by rw [map_one]; exact Prod.ext a d)
  exact ⟨_,z,by rw [y,u,one_smul]⟩

end Refinement

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
