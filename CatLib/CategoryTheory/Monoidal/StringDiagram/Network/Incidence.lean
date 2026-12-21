/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:36:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Network.Matrix

/-! # Incidence graphs for all constructors of progressive diagrams -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
variable {a b x y z w : Boundary I}
open Diagram Colors
open scoped Classical
namespace Network
variable (G : Network a b)

def through : (x : Boundary I) → Network x x
  | .empty => null
  | .wire i => wire i
  | .pair x y => (through x).tensor (through y)

def frame : (k : Frame I) → Network (k.plug a) (k.plug b)
  | .hole => G
  | .left x k => (through x).tensor (frame k)
  | .right k x => (frame k).tensor (through x)

@[simp] theorem weight_through (x : Boundary I) : (through x).weight = 0 := by
  induction x <;> simp_all [through]

@[simp] theorem weight_frame (k : Frame I) : (G.frame k).weight = G.weight := by
  induction k <;> simp_all [frame]

@[simp] theorem matrix_through (x : Boundary I) : (through x).matrix = 𝟙 _ := by
  induction x <;> simp_all [through,matrix_tensor,obj]

theorem matrix_frame (k : Frame I) :
    (G.frame k).matrix = k.place (palette I) G.matrix := by
  induction k <;> simp_all [frame,matrix_tensor,Frame.place]

end Network

namespace Diagram

/-- Identity strings receive bivalent vertices. Edges are internal wires,
with one entry per wire even when endpoints coincide. -/
def network : {a b : Boundary I} → Diagram I a b → Network a b
  | _,_,.box x y => .box x y
  | _,_,.identity x => .through x
  | _,_,.parallel d e => (network d).tensor (network e)
  | _,_,.reframe p q d => (network d).reframe p q
  | _,_,.after k d e => (network d).seq ((network e).frame k)
  | _,_,.before k d e => ((network d).frame k).seq (network e)
  | _,_,@forward _ _ _ x _ z d e =>
    (((network d).tensor (.through z)).reframe (.refl _) (.assoc _ _ _)).seq
      ((Network.through x).tensor (network e))
  | _,_,@backward _ _ _ x _ z d e =>
    (((Network.through x).tensor (network d)).reframe (.refl _) (.symm (.assoc _ _ _))).seq
      ((network e).tensor (.through z))

theorem network_weight (d : Diagram I a b) : d.network.weight = d.weight := by
  induction d <;> simp_all [network,weight]

theorem network_excess (d : Diagram I a b) :
    d.excess = (d.network.edges.length : ℤ) - Fintype.card d.network.V + 1 := by
  rw [excess,← network_weight,Network.weight]
  omega

theorem network_matrix (d : Diagram I a b) : d.network.matrix = d.ink := by
  induction d with
  | box a b => exact Network.matrix_box a b
  | identity a => exact Network.matrix_through a
  | reframe p q d h => rw [network,Network.matrix_reframe,h]; rfl
  | parallel d e h k => rw [network,Network.matrix_tensor,h,k]; rfl
  | after r d e h k => rw [network,Network.matrix_seq,Network.matrix_frame,h,k]; rfl
  | before r d e h k => rw [network,Network.matrix_seq,Network.matrix_frame,h,k]; rfl
  | forward d e h k | backward d e h k =>
    rw [network,Network.matrix_seq,Network.matrix_reframe,Network.matrix_tensor,
      Network.matrix_tensor,h,k,Network.matrix_through,Network.matrix_through]
    simp only [Move.iso,Iso.refl_hom,id_comp,tensorHom_id,id_tensorHom,Category.assoc]
    rfl

end Diagram
end CatLib.StringDiagram
