import Solutions.M08c2_Poly
import Solutions.M04b_Basic
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.PointCode
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.ListMapDedup

/-! The optional point representation and addition algorithm follow BinaryPT.Point
from the MIT-licensed binary-logarithms port, specialized to odd cubics. -/

noncomputable section
namespace FixedDLP.Prove2Me.M08c2
open BinaryPT WeierstrassCurve
set_option maxHeartbeats 1200000

instance {F : Type} [Field F] [Pack F] : Pack (CubicModel F) :=
  ⟨fun E => encode (E.a2,E.a1,E.a0)⟩

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  {E : ∀ i, CubicModel (K i)} {a b : ∀ i, (E i).Point} {x y : ∀ i, K i}

lemma coeffs (h : P X E) : P X (fun i => ((E i).a2,(E i).a1,(E i).a0)) := h

lemma code (h : P X a) : P X (fun i => pointCode (a i)) := h

lemma zeroPt (X : I → Tree) (E : ∀ i, CubicModel (K i)) :
    P X (fun i => (0 : (E i).Point)) := P.const X (Tree.num 0)

lemma boundedPt (H : PField X K) (E : ∀ i, CubicModel (K i)) :
    Bounded X (fun i => (E i).Point) := by
  obtain ⟨d, hd⟩ := (H.bounded.prod H.bounded).option
  exact ⟨d, fun i q => hd i (pointCode q)⟩

lemma coordX (H : PField X K) (ha : P X a) : P X (fun i => (a i).xCoord) :=
  ((code ha).getD (H.zero.pair H.zero)).fst.congr fun i => by cases a i <;> rfl

lemma coordY (H : PField X K) (ha : P X a) : P X (fun i => (a i).yCoord) :=
  ((code ha).getD (H.zero.pair H.zero)).snd.congr fun i => by cases a i <;> rfl

lemma optX (H : PField X K) (ha : P X a) : P X (fun i => pointX (a i)) :=
  ((code ha).isSome.bite (coordX H ha).some (P.none X _)).congr fun i => by cases a i <;> rfl

lemma optY (H : PField X K) (ha : P X a) : P X (fun i => pointY (a i)) :=
  ((code ha).isSome.bite (coordY H ha).some (P.none X _)).congr fun i => by cases a i <;> rfl

lemma ofXY (H : PField X K) (h : P X (fun i => pointX (a i)))
    (g : P X (fun i => pointY (a i))) : P X a :=
  (h.isSome.bite ((h.getD H.zero).pair (g.getD H.zero)).some (P.none X _)).of_encode
    fun i => by cases a i <;> rfl

lemma negPt (H : PField X K) (ha : P X a) : P X (fun i => -a i) := by
  refine ((code ha).isSome.bite ((coordX H ha).pair (H.neg (coordY H ha))).some
    (P.none X _)).of_encode ?_
  intro i
  cases a i with
  | zero => rfl
  | some x y e =>
    change encode (some (x,-y)) = encode (Affine.Point.some x ((E i).curve.toAffine.negY x y) _)
    simp [Affine.negY,CubicModel.curve]; rfl

lemma evalCubic (H : PField X K) (hE : P X E) (hx : P X x) :
    P X (fun i => (E i).polynomial.eval (x i)) := by
  have h := coeffs hE
  exact (H.add (H.add (H.add (H.pow hx (P.const X 3))
    (H.mul h.fst (H.pow hx (P.const X 2)))) (H.mul h.snd.fst hx)) h.snd.snd).congr
      fun i => by simp [CubicModel.polynomial]

lemma twist (H : PField X K) (hE : P X E) (hx : P X x) :
    P X (fun i => (E i).twist (x i)) := by
  have h := coeffs hE
  exact (H.mul hx h.fst).pair ((H.mul (H.pow hx (P.const X 2)) h.snd.fst).pair
    (H.mul (H.pow hx (P.const X 3)) h.snd.snd))

variable [∀ i, DecidableEq (K i)]

lemma addPt (H : PField X K) (hE : P X E) (ha : P X a) (hb : P X b) :
    P X (fun i => a i + b i) := by
  let W := fun i => (E i).curve.toAffine
  let m := fun i => (W i).slope (a i).xCoord (b i).xCoord (a i).yCoord (b i).yCoord
  have hz := coordX H ha
  have hu := coordX H hb
  have hw := coordY H ha
  have hv := coordY H hb
  have h := coeffs hE
  have h2 : P X (fun i => (2 : K i)) := (H.add H.one H.one).congr fun _ => by norm_num
  have h3 : P X (fun i => (3 : K i)) := (H.add h2 H.one).congr fun _ => by norm_num
  have ht := H.div
    (H.add (H.add (H.mul h3 (H.pow hz (P.const X 2))) (H.mul (H.mul h2 h.fst) hz)) h.snd.fst)
    (H.sub hw (H.neg hw))
  have hs := H.div (H.sub hw hv) (H.sub hz hu)
  have hy := H.eq hw (H.neg hv)
  have hm : P X m := ((H.eq hz hu).ite (hy.ite H.zero ht) hs).congr fun i => by
    simp [m,W,Affine.slope, CubicModel.curve,Affine.negY]
  have hx : P X (fun i => (W i).addX (a i).xCoord (b i).xCoord (m i)) :=
    (H.sub (H.sub (H.sub (H.pow hm (P.const X 2)) h.fst) hz) hu).congr
      fun _ => by simp [W, Affine.addX,CubicModel.curve]
  have hY : P X (fun i => (W i).addY (a i).xCoord (b i).xCoord (a i).yCoord (m i)) :=
    (H.neg (H.add (H.mul hm (H.sub hx hz)) hw)).congr
      fun _ => by simp [W,Affine.addY,Affine.negY,CubicModel.curve]
  have he : P X (fun i => decide ((a i).xCoord = (b i).xCoord ∧
      (a i).yCoord = (W i).negY (b i).xCoord (b i).yCoord)) :=
    ((H.eq hz hu).band hy).congr fun _ => by simp [W,Affine.negY,CubicModel.curve]; rfl
  have hc := he.ite (P.none X _) (hx.pair hY).some
  refine ((code ha).isNone.bite (code hb) ((code hb).isNone.bite (code ha) hc)).of_encode ?_
  intro i
  dsimp only [m,W]
  cases a i <;> cases b i
  any_goals rfl
  simp only [pointCode, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
    Affine.Point.add_def, Affine.Point.add,Affine.Point.xCoord,Affine.Point.yCoord]
  split
  · exact congrArg (encode (A := Option (K i × K i))) (ite_eq_left ‹_ ∧ _›)
  · exact congrArg (encode (A := Option (K i × K i))) (ite_eq_right ‹¬(_ ∧ _)›)

lemma subPt (H : PField X K) (hE : P X E) (ha : P X a) (hb : P X b) :
    P X (fun i => a i - b i) :=
  (addPt H hE ha (negPt H hb)).congr fun _ => (sub_eq_add_neg ..).symm

lemma mulPt {n : I → ℕ} (H : PField X K) (hE : P X E) (hn : P X n) (ha : P X a) :
    P X (fun i => n i • a i) := by
  apply P.addMonoidNSMul (zeroPt X E) _ (boundedPt H E) hn ha
  intro J Y σ g u v hu hv
  exact addPt (H.pull g) (hE.pull g) hu hv

end FixedDLP.Prove2Me.M08c2
