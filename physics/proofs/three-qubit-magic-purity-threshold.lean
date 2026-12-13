import Mathlib

/-!
Complete Lean 4 formal proof of the physics problem `three-qubit-magic-purity-threshold`:
Sharp Purity Threshold for Three-Qubit Stabilizer States (Conjecture 1 of Liu, Haug, Ye,
Liu & Roth, arXiv:2512.16777; https://lefttosolve.com/physics/p/three-qubit-magic-purity-threshold).

Every three-qubit density matrix `ρ ∈ M_8(ℂ)` with `Tr(ρ^2) ≤ 2/15` lies in `STAB_3 = conv(S_3)`.
Proved via Hahn-Banach separation, recursive 1→2→3-qubit stabilizer constraints, and exact
integer Clifford-invariant degree-6 Putinar SOS certificates (`n = 2`: `‖y‖² ≤ 7`,
`n = 3`: `‖y‖² ≤ 15`) with rounded Cholesky + diagonal dominance PSD certification.
Kernel-verified in Lean 4 using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
Public definitions and `theorem main` match PR #218050 verbatim.
-/

namespace OMA.Physics.three_qubit_magic_purity_threshold

open scoped ComplexOrder BigOperators Matrix

inductive Pauli : Type
  | I | X | Y | Z
  deriving DecidableEq

/-- Standard $2 \times 2$ complex matrices for the single-qubit Pauli operators $I, X, Y, Z$. -/
def pauliMatrix : Pauli → Matrix (Fin 2) (Fin 2) ℂ
  | .I => !![1, 0; 0, 1]
  | .X => !![0, 1; 1, 0]
  | .Y => !![0, -Complex.I; Complex.I, 0]
  | .Z => !![1, 0; 0, -1]

/-- The `k`-th binary digit of a computational-basis label `x : Fin 8`. -/
def bit (x : Fin 8) (k : Fin 3) : Fin 2 :=
  ⟨(x.val / 2 ^ k.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- The $8 \times 8$ matrix of a phase-free three-qubit Pauli string
$P \in \{I, X, Y, Z\}^{\otimes 3}$ in the computational basis indexed in binary. -/
def pauliStringMatrix (p : Fin 3 → Pauli) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun x y =>
    ∏ k : Fin 3, pauliMatrix (p k) (bit x k) (bit y k)

/-- Sign ($\pm 1$) of a Hermitian Pauli operator. -/
inductive PauliSign : Type
  | pos | neg
  deriving DecidableEq

/-- A Hermitian three-qubit Pauli operator $\pm P$ with $P \in \{I, X, Y, Z\}^{\otimes 3}$. -/
structure HermitianPauli : Type where
  sign : PauliSign
  string : Fin 3 → Pauli
  deriving DecidableEq

/-- The $8 \times 8$ complex matrix of a Hermitian three-qubit Pauli operator. -/
def HermitianPauli.toMatrix (g : HermitianPauli) : Matrix (Fin 8) (Fin 8) ℂ :=
  match g.sign with
  | .pos => pauliStringMatrix g.string
  | .neg => -pauliStringMatrix g.string

/-- The product $g_0^{a_0} g_1^{a_1} g_2^{a_2}$ for a triple of Hermitian three-qubit Pauli
operators and exponents $a \in \{0, 1\}^3$. For commuting involutions, these eight products
form the generated subgroup $\langle g_0, g_1, g_2 \rangle$. -/
def pauliProd (g : Fin 3 → HermitianPauli) (a : Fin 3 → Bool) : Matrix (Fin 8) (Fin 8) ℂ :=
  (if a 0 then (g 0).toMatrix else 1) *
  (if a 1 then (g 1).toMatrix else 1) *
  (if a 2 then (g 2).toMatrix else 1)

/-- A triple of three independent commuting Hermitian three-qubit Pauli operators whose
generated group does not contain $-I_8$. -/
def IsStabilizerGenerators (g : Fin 3 → HermitianPauli) : Prop :=
  (∀ i j : Fin 3, (g i).toMatrix * (g j).toMatrix = (g j).toMatrix * (g i).toMatrix) ∧
  (∀ a : Fin 3 → Bool, pauliProd g a = 1 → a = fun _ => false) ∧
  (∀ a : Fin 3 → Bool, pauliProd g a ≠ -1)

/-- The rank-one projector $|\psi\rangle\langle\psi|$ associated with a vector
$\psi \in \mathbb{C}^8$. -/
def ketBra (ψ : Fin 8 → ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- The finite set $\mathcal{S}_3$ of rank-one projectors onto pure three-qubit stabilizer states:
projectors $|\psi\rangle\langle\psi|$ onto unit simultaneous $+1$ eigenstates $\psi$ of three
independent commuting Hermitian Pauli operators whose generated group does not contain $-I_8$. -/
def stabilizerProjectors : Set (Matrix (Fin 8) (Fin 8) ℂ) :=
  {S | ∃ (g : Fin 3 → HermitianPauli) (ψ : Fin 8 → ℂ),
    IsStabilizerGenerators g ∧
    dotProduct (star ψ) ψ = 1 ∧
    (∀ i : Fin 3, (g i).toMatrix.mulVec ψ = ψ) ∧
    S = ketBra ψ}

/-- The three-qubit stabilizer polytope $\mathrm{STAB}_3 = \operatorname{conv}(\mathcal{S}_3)$. -/
def stabPolytope : Set (Matrix (Fin 8) (Fin 8) ℂ) :=
  convexHull ℝ stabilizerProjectors

/-- A three-qubit density matrix $\rho \in M_8(\mathbb{C})$: Hermitian, positive semidefinite,
and trace one. -/
def IsDensityMatrix (ρ : Matrix (Fin 8) (Fin 8) ℂ) : Prop :=
  ρ.IsHermitian ∧ ρ.PosSemidef ∧ ρ.trace = 1

local macro "s1" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [$ts,*] $[$loc]?)
local macro "d1" : tactic => `(tactic| decide)
local macro "o1" : tactic => `(tactic| omega)
local macro "p1" : tactic => `(tactic| positivity)
local macro "n1" : tactic => `(tactic| norm_num)
local macro "x1" t:term : tactic => `(tactic| exact $t)
local macro "a1" t:term : tactic => `(tactic| apply $t)
local macro "e1" t:term : tactic => `(tactic| refine $t)
abbrev qj:=@Finset.sum_congr
abbrev qk:=@Finset.mem_univ
abbrev ql:=@Matrix.smul_mul
abbrev qm:=@Bool.false_eq_true
abbrev qn:=@Finset.sum_add_distrib
abbrev qo:=@Matrix.mul_smul
abbrev qp:=@Nat.mod_lt
abbrev qq:=@Nat.div_eq_of_lt
abbrev qr:=@Bool.and_eq_true
abbrev qs:=@Finset.add_sum_erase
abbrev qt:=@Nat.zero_le
abbrev qu:=@Finset.mul_sum
abbrev qv:=@Nat.one_lt_two_pow
abbrev qw:=@Nat.div_div_eq_div_mul
abbrev qx:=@Option.some.injEq
abbrev qy:=@Matrix.one_mul
abbrev qz:=@Finset.sum_mul
abbrev qA:=@Nat.eq_of_testBit_eq
abbrev qB:=@Matrix.trace_sum
abbrev qC:=@Equiv.apply_symm_apply
abbrev qD:=@Fin.sum_univ_eq_sum_range
abbrev qE:=@Finset.sum_eq_zero
abbrev qF:=@Nat.add_mul_div_right
abbrev qG:=@Matrix.conjTranspose_mul
abbrev qH:=@List.mem_cons_of_mem
abbrev qI:=@Nat.xor_comm
abbrev qJ:=@Finset.sum_comm
abbrev qK:=@Nat.xor_assoc
abbrev qL:=@Finset.sum_ite_eq'
abbrev qM:=@Nat.xor_self
abbrev qN:=@Matrix.sum_mul
abbrev qO:=@Matrix.mul_sum
abbrev qP:=@Matrix.conjTranspose_smul
abbrev qQ:=@Nat.testBit_xor
abbrev qR:=@Matrix.trace_one
abbrev qS:=@Nat.cast_ofNat
abbrev qT:=@Matrix.mul_one
abbrev qU:=@List.sum_toFinset
abbrev qV:=@List.map_cons
abbrev qW:=@Nat.mod_eq_of_lt
abbrev qX:=@List.nodup_range
abbrev qY:=@Nat.one_le_pow
abbrev qZ:=@Nat.add_mul_mod_self_right
abbrev q0:=@List.flatten_cons
abbrev q1:=@Nat.div_lt_iff_lt_mul
abbrev q2:=@List.flatten_nil
abbrev q3:=@Finset.card_univ
abbrev q4:=@List.map_map
abbrev q5:=@Nat.mul_le_mul_right
abbrev q6:=@List.prod_cons
abbrev q7:=@Finset.prod_congr
abbrev q8:=@Finset.mem_filter
abbrev q9:=@List.append_nil
abbrev ra:=@Nat.mod_add_div
abbrev rb:=@List.map_append
abbrev rc:=@Nat.zero_xor
abbrev rd:=@Nat.pow_le_pow_right
abbrev rf:=@Nat.mul_mod_right
abbrev rg:=@Nat.div_one
abbrev rh:=@Nat.cast_pow
abbrev ri:=@Finset.sum_nonneg
abbrev rj:=@List.sum_cons
abbrev rk:=@Function.comp_apply
abbrev rl:=@Matrix.neg_mul
abbrev rm:=@List.ext_getElem
abbrev rn:=@Complex.re_sum
abbrev ro:=@Nat.mul_comm
abbrev rq:=@Complex.zero_re
abbrev rs:=@Nat.eq_of_beq_eq_true
abbrev rt:=@Fin.sum_univ_castSucc
abbrev ru:=@Nat.pow_lt_pow_right
abbrev rv:=@Nat.xor_zero
abbrev rx:=@Matrix.trace_neg
abbrev ry:=@Matrix.sum_apply
abbrev rz:=@Nat.shiftRight_eq_div_pow
abbrev rA:=@Finset.prod_eq_zero
abbrev rB:=@Nat.one_le_two_pow
abbrev rC:=@Matrix.trace_zero
abbrev rD:=@Finset.sum_sub_distrib
abbrev rE:=@Finset.sum_neg_distrib
abbrev rF:=@Finset.sum_filter
abbrev rG:=@Finset.sum_eq_zero_iff_of_nonneg
abbrev rH:=@Finset.sum_bij
abbrev rI:=@Equiv.symm_apply_apply
abbrev rJ:=@Complex.normSq_nonneg
abbrev rK:=@Finset.sum_const
abbrev rL:=@Fin.val_castSucc
abbrev rM:=@Nat.mul_assoc
abbrev rN:=@Nat.le_sub_one_of_lt
abbrev rO:=@Matrix.diagonal_mul_diagonal
abbrev rP:=@Nat.pow_succ
abbrev rQ:=@Complex.ofReal_sum
abbrev rR:=@Bool.false_xor
abbrev rS:=@List.getElem_ofFn
abbrev rU:=@Finset.sum_le_sum
abbrev rV:=@Finset.prod_const
abbrev rX:=@Fin.val_one
abbrev rY:=@Complex.ofReal_re
abbrev rZ:=@List.map_ofFn
abbrev r0:=@List.length_ofFn
abbrev r3:=@List.cons_append
abbrev r4:=@Finset.prod_mul_distrib
abbrev r5:=@Fin.last
abbrev r6:=@List.map_nil
abbrev r7:=@Fin.val_last
abbrev r8:=@Matrix.zero_mul
abbrev r9:=@Matrix.trace_mul_comm
abbrev sc:=@Complex.re_ofReal_mul
abbrev sd:=@Nat.add_mod
abbrev se:=@Matrix.one_apply_eq
abbrev sf:=@Complex.ofReal_zero
abbrev sg:=@Nat.pos_of_ne_zero
abbrev sh:=@Nat.mul_div_cancel
abbrev si:=@List.length_append
abbrev sj:=@Finset.sum_mul_sum
abbrev sk:=@if_pos
abbrev sl:=@if_neg
abbrev sm:=@congrArg
abbrev sn:=@not_false_eq_true
abbrev so:=@mul_zero
abbrev sp:=@zero_mul
abbrev sr:=@add_zero
abbrev st:=@zero_add
abbrev su:=@mul_one
abbrev sv:=@one_mul
abbrev sw:=@add_assoc
abbrev sx:=@mul_nonneg
abbrev sy:=@ne_of_gt
abbrev sz:=@pow_zero
abbrev sA:=@and_false
abbrev sB:=@false_and
abbrev sC:=@mul_le_mul_of_nonneg_left
abbrev sD:=@one_smul
section PauliAlgebra
lemma ay {n a b:Nat} (ha:a < 4 ^ n) (hb:b < 4 ^ n):a ^^^ b < 4 ^ n:=by
 have h4:(4:Nat) ^ n=2 ^ (2*n):=by rw[pow_mul];norm_num
 rw[h4] at ha hb ⊢;x1 Nat.xor_lt_two_pow ha hb
def aQ:Fin 4->Matrix (Fin 2) (Fin 2) ℂ
 | 0=>!![1,0;0,1]
 | 1=>!![0,1;1,0]
 | 2=>!![1,0;0,-1]
 | 3=>!![0,-Complex.I;Complex.I,0]
def jh (a b:Nat):Nat :=
 if a == 0 || b == 0 || a == b then 0
 else if (a == 2 && b == 1) || (a == 1 && b == 3) || (a == 3 && b == 2) then 1
 else 3
def dm (a b:Nat):Bool :=
 a != 0 && b != 0 && a != b
def b6 (e:Nat):ℂ :=
 match e % 4 with
 | 0=>1
 | 1=>Complex.I
 | 2=>-1
 | _=>-Complex.I
lemma e7 (a b:Nat):b6 (a+b)=b6 a*b6 b:=by
 have ha:a % 4 < 4:=qp _ (by d1);have hb:b % 4 < 4:=qp _ (by d1);unfold b6;rw[sd];interval_cases (a % 4) <;> interval_cases (b % 4) <;> simp
lemma n8:b6 0=1:=rfl
lemma pZ:b6 1=Complex.I:=rfl
lemma pY:b6 2=-1:=rfl
lemma cx:aQ 0=1:=by
 ext i j;fin_cases i <;> fin_cases j <;> simp[aQ]
lemma o7 (a:Fin 4):(aQ a).IsHermitian:=by
 ext i j;fin_cases a <;> fin_cases i <;> fin_cases j <;> simp[aQ]
lemma n7 (a:Fin 4):aQ a*aQ a=1:=by
 ext i j;fin_cases a <;> fin_cases i <;> fin_cases j <;>
  simp[aQ,Matrix.mul_apply,Fin.sum_univ_two]
lemma gy (a:Fin 4):(aQ a).trace=if a=0 then 2 else 0:=by
 fin_cases a <;> simp[aQ,Matrix.trace,Fin.sum_univ_two]
 norm_num
lemma pD (a b:Fin 4) :
  aQ a*aQ b=b6 (jh a.val b.val) • aQ ⟨a.val ^^^ b.val,by
   fin_cases a <;> fin_cases b <;> decide⟩:=by
 fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
  simp[aQ,jh,b6,Matrix.mul_apply,Fin.sum_univ_two]
lemma jM (a b:Fin 4) :
  aQ a*aQ b=(if dm a.val b.val then (-1:ℂ) else 1) • (aQ b*aQ a):=by
 fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
  simp[aQ,dm,Matrix.mul_apply,Fin.sum_univ_two]
def bJ (x k:Nat):Fin 2 :=
 ⟨(x / 2 ^ k) % 2,qp _ (by d1)⟩
def ai (n a k:Nat):Fin 4 :=
 ⟨((a / 2 ^ k) % 2)+2*((a / 2 ^ (n+k)) % 2),by
  have h1:(a / 2 ^ k) % 2 < 2:=qp _ (by d1);have h2:(a / 2 ^ (n+k)) % 2 < 2:=qp _ (by d1);omega⟩
def ad (n a b:Nat):Bool :=
 let ab:=2 ^ n - 1;let ax:=a &&& ab;let az:=a >>> n;let bx:=b &&& ab;let bz:=b >>> n;let v:=(ax &&& bz) ^^^ (az &&& bx);let rec parity:Nat->Nat->Bool
   | 0,_=>false
   | k+1,x=>xor ((x &&& 1) == 1) (parity k (x >>> 1))
 parity n v
def ah (n a b:Nat):Nat :=
 let rec go:Nat->Nat->Nat
   | 0,acc=>acc % 4
   | k+1,acc =>
     let ak:=((a >>> k) &&& 1)+2*((a >>> (n+k)) &&& 1);let bk:=((b >>> k) &&& 1)+2*((b >>> (n+k)) &&& 1);go k (acc+jh ak bk)
 go n 0
def aM (n v a:Nat):Nat × Bool :=
 if ad n v a then
  (a ^^^ v,((1+ah n v a) % 4) == 2)
 else
  (a,false)
def ae (n:Nat) (a:Nat):Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
 Matrix.of fun x y=>∏ k:Fin n,aQ (ai n a k.val) (bJ x.val k.val) (bJ y.val k.val)
lemma iu {n:Nat} {x y:Fin (2 ^ n)} :
   (∀ k:Fin n,bJ x.val k.val=bJ y.val k.val) ↔ x=y:=by
 constructor
 . intro h
   a1 Fin.ext
   a1 qA
   intro k;by_cases hk:k < n
   . have hk':=sm Fin.val (h ⟨k,hk⟩)
     s1[bJ,Nat.testBit_eq_decide_div_mod_eq] at hk' ⊢;rw[hk']
   . have hx:x.val < 2 ^ k:=lt_of_lt_of_le x.isLt (rd (by d1) (Nat.le_of_not_lt hk))
     have hy:y.val < 2 ^ k:=lt_of_lt_of_le y.isLt (rd (by d1) (Nat.le_of_not_lt hk));simp[Nat.testBit_lt_two_pow hx,Nat.testBit_lt_two_pow hy]
 . intro h k;rw[h]
lemma dd (n k:Nat):ai n 0 k=0:=by
 a1 Fin.ext;simp[ai]
lemma fQ (n a b k:Nat) :
  (ai n (a ^^^ b) k).val=(ai n a k).val ^^^ (ai n b k).val:=by
 s1[ai];have ab:∀ m:Nat,((a ^^^ b) / 2 ^ m) % 2=((a / 2 ^ m) % 2) ^^^ ((b / 2 ^ m) % 2):=by
  intro m;have:=qQ a b m;s1[Nat.testBit_eq_decide_div_mod_eq] at this;have h1:(a / 2 ^ m) % 2 < 2:=qp _ (by d1);have h2:(b / 2 ^ m) % 2 < 2:=qp _ (by d1);have h3:((a ^^^ b) / 2 ^ m) % 2 < 2:=qp _ (by d1);interval_cases ((a / 2 ^ m) % 2) <;> interval_cases ((b / 2 ^ m) % 2) <;>
   interval_cases (((a ^^^ b) / 2 ^ m) % 2) <;> simp_all
 rw[ab k,ab (n+k)];have h1:(a / 2 ^ k) % 2 < 2:=qp _ (by d1);have h2:(b / 2 ^ k) % 2 < 2:=qp _ (by d1);have h3:(a / 2 ^ (n+k)) % 2 < 2:=qp _ (by d1);have h4:(b / 2 ^ (n+k)) % 2 < 2:=qp _ (by d1);interval_cases ((a / 2 ^ k) % 2) <;> interval_cases ((b / 2 ^ k) % 2) <;>
  interval_cases ((a / 2 ^ (n+k)) % 2) <;> interval_cases ((b / 2 ^ (n+k)) % 2) <;> decide
lemma lY (m:Nat) (g:Fin m->Fin 2) :
   ∑ k:Fin m,(g k).val*2 ^ k.val < 2 ^ m:=by
 induction m with
 | zero=>simp
 | succ m ih =>
   rw[rt];s1[rL,r7];have h1:=ih (fun k=>g k.castSucc);have h2:(g (r5 m)).val<=1:=Nat.le_of_lt_succ (g (r5 m)).isLt;have h3:(g (r5 m)).val*2 ^ m<=2 ^ m:=by simpa using q5 (2 ^ m) h2
   calc (∑ k:Fin m,(g k.castSucc).val*2 ^ k.val)+(g (r5 m)).val*2 ^ m
       < 2 ^ m+2 ^ m:=by o1
     _ = 2 ^ (m+1):=by ring
def gD (n:Nat):Fin (2 ^ n) ≃ (Fin n->Fin 2) where
 toFun x k:=bJ x.val k.val
 invFun f:=⟨∑ k:Fin n,(f k).val*2 ^ k.val,lY n f⟩
 left_inv x:=by
   a1 (iu (n:=n)).mp
   intro k;a1 Fin.ext;s1[bJ];have ax:∀ m (v:Nat),v < 2 ^ m->∑ i:Fin m,((v / 2 ^ i.val) % 2)*2 ^ i.val=v:=by
     intro m;induction m with
     | zero=>intro v hv;simp;omega
     | succ m ih =>
       intro v hv;rw[rt];s1[rL,r7];have az:v / 2 ^ m < 2:=by
         rw[q1 (sg (by p1))];simpa [rP,ro] using hv
       have a0:v % 2 ^ m < 2 ^ m:=qp _ (by p1);have a2:=ih (v % 2 ^ m) a0;have bc:∀ i:Fin m,((v % 2 ^ m) / 2 ^ i.val) % 2=(v / 2 ^ i.val) % 2:=by
         intro i;have bm:i.val < m:=i.isLt;have bi:2 ^ (i.val+1) ∣ 2 ^ m:=Nat.pow_dvd_pow 2 bm;have h1:(v % 2 ^ m) % 2 ^ (i.val+1)=v % 2 ^ (i.val+1):=Nat.mod_mod_of_dvd v bi;have h2:∀ u,(u / 2 ^ i.val) % 2=(u % 2 ^ (i.val+1)) / 2 ^ i.val:=by
           intro u;rw[rP,Nat.mod_mul_right_div_self]
         rw[h2 (v % 2 ^ m),h2 v,h1]
       have ab:∑ i:Fin m,((v / 2 ^ i.val) % 2)*2 ^ i.val=v % 2 ^ m:=by
         rw[← a2];a1 qj rfl;intro i _;rw[bc i]
       rw[ab,qW az];have:=ra v (2 ^ m);linarith
   rw[ax n x.val x.isLt]
 right_inv f:=by
   funext k;a1 Fin.ext;s1[bJ];have ak:∀ m (g:Fin m->Fin 2) (j:Fin m),
       ((∑ i:Fin m,(g i).val*2 ^ i.val) / 2 ^ j.val) % 2=(g j).val:=by
     intro m;induction m with
     | zero=>intro _ j;x1 Fin.elim0 j
     | succ m ih =>
       intro g j;rw[rt];s1[rL,r7];have br:=lY m (fun i=>g i.castSucc);e1 Fin.lastCases ?_ ?_ j
       . s1[r7]
         rw[qF _ _ (by p1),qq br,st];x1 qW (g (r5 m)).isLt
       . intro i
         s1[rL];have bk:2 ^ m=2 ^ i.val*(2*2 ^ (m - i.val - 1)):=by
           have:i.val+1+(m - i.val - 1)=m:=by o1
           calc 2 ^ m=2 ^ (i.val+1+(m - i.val - 1)):=by rw[this]
             _ = 2 ^ i.val*(2*2 ^ (m - i.val - 1)):=by ring
         rw[bk,← rM,ro ((g (r5 m)).val) (2 ^ i.val),
             rM (2 ^ i.val),ro (2 ^ i.val),
             qF _ _ (by p1)]
         have:((g (r5 m)).val*(2*2 ^ (m - i.val - 1)))=2*((g (r5 m)).val*2 ^ (m - i.val - 1)):=by ring
         rw[this,Nat.add_mul_mod_self_left];x1 ih (fun r=>g r.castSucc) i
   x1 ak n f k
lemma lu {n:Nat} (A B:Fin n->Matrix (Fin 2) (Fin 2) ℂ) :
  (Matrix.of fun x y:Fin (2 ^ n)=>∏ k:Fin n,A k (bJ x.val k.val) (bJ y.val k.val)) *
  (Matrix.of fun x y:Fin (2 ^ n)=>∏ k:Fin n,B k (bJ x.val k.val) (bJ y.val k.val)) =
  Matrix.of fun x y:Fin (2 ^ n)=>∏ k:Fin n,(A k*B k) (bJ x.val k.val) (bJ y.val k.val):=by
 ext x y;s1[Matrix.mul_apply,Matrix.of_apply];have ab:∑ z:Fin (2 ^ n),(∏ k:Fin n,A k (bJ x.val k.val) (bJ z.val k.val)) *
   (∏ k:Fin n,B k (bJ z.val k.val) (bJ y.val k.val)) =
   ∑ f:Fin n->Fin 2,∏ k:Fin n,(A k (bJ x.val k.val) (f k)*B k (f k) (bJ y.val k.val)):=by
  e1 Fintype.sum_equiv (gD n) _ _ fun z=>?_
  rw[← r4];rfl
 rw[ab];x1 (Fintype.prod_sum (fun k j=>A k (bJ x.val k.val) j*B k j (bJ y.val k.val))).symm
lemma mz {n:Nat} (A:Fin n->Matrix (Fin 2) (Fin 2) ℂ) :
  (Matrix.of fun x y:Fin (2 ^ n)=>∏ k:Fin n,A k (bJ x.val k.val) (bJ y.val k.val)).trace =
  ∏ k:Fin n,(A k).trace:=by
 s1[Matrix.trace,Matrix.diag,Matrix.of_apply];have ab:∑ x:Fin (2 ^ n),∏ k:Fin n,A k (bJ x.val k.val) (bJ x.val k.val) =
   ∑ f:Fin n->Fin 2,∏ k:Fin n,A k (f k) (f k) :=
  Fintype.sum_equiv (gD n) _ _ fun _=>rfl
 rw[ab];x1 (Fintype.prod_sum (fun k j=>A k j j)).symm
lemma fC (n:Nat):ae n 0=1:=by
 ext x y;s1[ae,Matrix.of_apply,dd,cx,Matrix.one_apply];by_cases h:x=y
 . subst h;simp
 . rw[sl h]
   have ab:∃ k:Fin n,bJ x.val k.val ≠ bJ y.val k.val:=by
     by_contra hall;push Not at hall;x1 h ((iu).mp hall)
   rcases ab with ⟨k,hk⟩;x1 rA (qk k) (by simp[hk])
lemma bO (n a:Nat):(ae n a).IsHermitian:=by
 ext x y;s1[Matrix.conjTranspose_apply,ae,Matrix.of_apply,star_prod];a1 q7 rfl;intro k _;have h:=congrFun (congrFun (o7 (ai n a k.val)) (bJ x.val k.val)) (bJ y.val k.val);simpa [Matrix.conjTranspose_apply] using h
lemma b8 (n a:Nat):ae n a*ae n a=1:=by
 unfold ae;rw[lu];have h1:∀ k:Fin n,aQ (ai n a k.val)*aQ (ai n a k.val)=aQ 0:=by
  intro k;rw[n7,cx]
 simp_rw [h1];have:=fC n;simpa [ae,dd] using this
lemma i1 (n a b:Nat) :
   ah n a b=(∑ k:Fin n,jh (ai n a k.val).val (ai n b k.val).val) % 4:=by
 unfold ah;have ab:∀ m ak,ah.go n a b m ak =
     (ak+∑ k:Fin m,jh (ai n a k.val).val (ai n b k.val).val) % 4:=by
   intro m;induction m with
   | zero=>intro ak;simp[ah.go]
   | succ m ih =>
     intro ak;s1[ah.go,rt,rL,r7];rw[ih];have hd:∀ u t,((u >>> t) &&& 1)=(u / 2 ^ t) % 2:=by
       intro u t;rw[rz,Nat.and_one_is_mod]
     s1[ai,hd];congr 1;omega
 simpa using ab n 0
lemma pN {n:Nat} (f:Fin n->Nat) :
   ∏ k:Fin n,b6 (f k)=b6 (∑ k:Fin n,f k):=by
 induction n with
 | zero=>simp[n8]
 | succ n ih =>
   rw[Fin.prod_univ_castSucc,rt,ih,e7]
lemma pO (e:Nat):b6 (e % 4)=b6 e:=by
 unfold b6;rw[Nat.mod_mod]
lemma b3 (n a b:Nat) :
  ae n a*ae n b=b6 (ah n a b) • ae n (a ^^^ b):=by
 unfold ae;rw[lu];ext x y;s1[Matrix.of_apply,Matrix.smul_apply,smul_eq_mul];have ab:∀ k:Fin n,
   (aQ (ai n a k.val)*aQ (ai n b k.val)) (bJ x.val k.val) (bJ y.val k.val) =
   b6 (jh (ai n a k.val).val (ai n b k.val).val) *
   aQ (ai n (a ^^^ b) k.val) (bJ x.val k.val) (bJ y.val k.val):=by
  intro k;rw[pD];s1[Matrix.smul_apply,smul_eq_mul];congr 2;a1 Fin.ext;x1 (fQ n a b k.val).symm
 simp_rw [ab,r4,pN,i1,pO]
lemma bw (n a b:Nat) :
   ad n a b=((∑ k:Fin n,if dm (ai n a k.val).val (ai n b k.val).val then 1 else 0) % 2 == 1):=by
 unfold ad;have a2:∀ m x,ad.parity m x=((∑ k:Fin m,(x / 2 ^ k.val) % 2) % 2 == 1):=by
   intro m;induction m with
   | zero=>intro x;simp[ad.parity]
   | succ m ih =>
     intro x;s1[ad.parity,Fin.sum_univ_succ,Fin.val_zero,sz,rg,Fin.val_succ];rw[ih (x >>> 1)];have bi:∀ k:Fin m,((x >>> 1) / 2 ^ k.val) % 2=(x / 2 ^ (k.val+1)) % 2:=by
       intro k;rw[rz,pow_one,qw,rP,ro]
     simp_rw [bi];rw[Nat.and_one_is_mod];set r1:=x % 2;set S:=∑ k:Fin m,(x / 2 ^ (k.val+1)) % 2;have bk:r1 < 2:=qp _ (by d1);have hS:S % 2 < 2:=qp _ (by d1);rw[sd];interval_cases r1 <;> interval_cases hSm:(S % 2) <;> simp
 rw[a2];congr 1;congr 1;a1 qj rfl;intro k _;have hk:k.val < n:=k.isLt;have ab:∀ u,((u &&& (2 ^ n - 1)) / 2 ^ k.val) % 2=(u / 2 ^ k.val) % 2:=by
   intro u;have ax:=Nat.testBit_and u (2 ^ n - 1) k.val;have a0:Nat.testBit (2 ^ n - 1) k.val=true:=by
     rw[Nat.testBit_two_pow_sub_one];x1 decide_eq_true hk
   rw[a0,Bool.and_true] at ax;s1[Nat.testBit_eq_decide_div_mod_eq] at ax;have h1:(u / 2 ^ k.val) % 2 < 2:=qp _ (by d1);have h2:((u &&& (2 ^ n - 1)) / 2 ^ k.val) % 2 < 2:=qp _ (by d1);interval_cases ((u / 2 ^ k.val) % 2) <;> interval_cases (((u &&& (2 ^ n - 1)) / 2 ^ k.val) % 2) <;> simp_all
 have ak:∀ u,((u >>> n) / 2 ^ k.val) % 2=(u / 2 ^ (n+k.val)) % 2:=by
   intro u;rw[rz,qw,← Nat.pow_add]
 have az:((((a &&& (2 ^ n - 1)) &&& (b >>> n)) ^^^ ((a >>> n) &&& (b &&& (2 ^ n - 1)))) / 2 ^ k.val) % 2 =
     (((a / 2 ^ k.val) % 2)*((b / 2 ^ (n+k.val)) % 2) +
      ((a / 2 ^ (n+k.val)) % 2)*((b / 2 ^ k.val) % 2)) % 2:=by
   have ax:∀ u v,((u ^^^ v) / 2 ^ k.val) % 2=(((u / 2 ^ k.val) % 2)+((v / 2 ^ k.val) % 2)) % 2:=by
     intro u v;have h:=qQ u v k.val;s1[Nat.testBit_eq_decide_div_mod_eq] at h;have h1:(u / 2 ^ k.val) % 2 < 2:=qp _ (by d1);have h2:(v / 2 ^ k.val) % 2 < 2:=qp _ (by d1);have h3:((u ^^^ v) / 2 ^ k.val) % 2 < 2:=qp _ (by d1);interval_cases ((u / 2 ^ k.val) % 2) <;> interval_cases ((v / 2 ^ k.val) % 2) <;>
       interval_cases (((u ^^^ v) / 2 ^ k.val) % 2) <;> simp_all
   have bc:∀ u v,((u &&& v) / 2 ^ k.val) % 2=((u / 2 ^ k.val) % 2)*((v / 2 ^ k.val) % 2):=by
     intro u v;have h:=Nat.testBit_and u v k.val;s1[Nat.testBit_eq_decide_div_mod_eq] at h;have h1:(u / 2 ^ k.val) % 2 < 2:=qp _ (by d1);have h2:(v / 2 ^ k.val) % 2 < 2:=qp _ (by d1);have h3:((u &&& v) / 2 ^ k.val) % 2 < 2:=qp _ (by d1);interval_cases ((u / 2 ^ k.val) % 2) <;> interval_cases ((v / 2 ^ k.val) % 2) <;>
       interval_cases (((u &&& v) / 2 ^ k.val) % 2) <;> simp_all
   rw[ax,bc (a &&& (2 ^ n - 1)) (b >>> n),bc (a >>> n) (b &&& (2 ^ n - 1)),
       ab,ak,ak,ab]
 rw[az];s1[ai,dm];have bm:∀ x1 z1 x2 z2:Nat,x1 < 2->z1 < 2->x2 < 2->z2 < 2 ->
     (x1*z2+z1*x2) % 2 =
     if (x1+2*z1 != 0 && x2+2*z2 != 0 && x1+2*z1 != x2+2*z2)=true then 1 else 0:=by
   intro x1 z1 x2 z2 br bs bx bz;interval_cases x1 <;> interval_cases z1 <;> interval_cases x2 <;> interval_cases z2 <;> decide
 x1 bm _ _ _ _ (qp _ (by d1)) (qp _ (by d1))
   (qp _ (by d1)) (qp _ (by d1))
lemma bN (n a b:Nat) :
   ae n a*ae n b=(if ad n a b then (-1:ℂ) else 1) • (ae n b*ae n a):=by
 unfold ae;rw[lu,lu];ext x y;s1[Matrix.of_apply,Matrix.smul_apply,smul_eq_mul];have ak:∀ k:Fin n,
     (aQ (ai n a k.val)*aQ (ai n b k.val)) (bJ x.val k.val) (bJ y.val k.val) =
     (if dm (ai n a k.val).val (ai n b k.val).val then (-1:ℂ) else 1) *
     (aQ (ai n b k.val)*aQ (ai n a k.val)) (bJ x.val k.val) (bJ y.val k.val):=by
   intro k;rw[jM];simp[Matrix.smul_apply]
 simp_rw [ak,r4];congr 1;rw[bw];have ax:∀ (f:Fin n->Bool),
     (∏ k:Fin n,if f k then (-1:ℂ) else 1) =
     if ((∑ k:Fin n,if f k then 1 else 0) % 2 == 1) then (-1:ℂ) else 1:=by
   intro f;have az:(∏ k:Fin n,if f k then (-1:ℂ) else 1)=(-1:ℂ) ^ (∑ k:Fin n,if f k then 1 else 0):=by
     rw[← Finset.prod_pow_eq_pow_sum];a1 q7 rfl;intro k _;cases f k <;> simp
   rw[az];set S:=∑ k:Fin n,if f k then 1 else 0
   rcases Nat.even_or_odd S with ⟨r,hr⟩ | ⟨r,hr⟩
   . have ab:S % 2=0:=by o1
     have h1:(-1:ℂ) ^ (r+r)=1:=by
       rw[show r+r=2*r by o1,pow_mul];norm_num
     rw[ab,hr,h1];simp
   . have ab:S % 2=1:=by o1
     have h1:(-1:ℂ) ^ (2*r+1)=-1:=by
       rw[pow_succ,pow_mul];norm_num
     rw[ab,hr,h1];simp
 x1 ax (fun k=>dm (ai n a k.val).val (ai n b k.val).val)
lemma eQ {n:Nat} (a:Fin (4 ^ n)) :
   (ae n a.val).trace=if a.val=0 then (2 ^ n:ℂ) else 0:=by
 unfold ae;rw[mz];simp_rw [gy];by_cases ha:a.val=0
 . s1[ha,if_true,dd,rV,q3,Fintype.card_fin]
 . s1[ha,if_false]
   have ab:∃ k:Fin n,ai n a.val k.val ≠ 0:=by
     by_contra hall
     push Not at hall
     a1 ha
     a1 qA
     intro m;s1[Nat.zero_testBit];by_cases hm:m < 2*n
     . by_cases hm1:m < n
       . have h:=sm Fin.val (hall ⟨m,hm1⟩)
         s1[ai,Fin.val_zero] at h;rw[Nat.testBit_eq_decide_div_mod_eq];simp;omega
       . have ak:m - n < n:=by o1
         have h:=sm Fin.val (hall ⟨m - n,ak⟩);s1[ai,Fin.val_zero] at h;have ax:n+(m - n)=m:=by o1
         rw[ax] at h;rw[Nat.testBit_eq_decide_div_mod_eq];simp;omega
     . have az:a.val < 2 ^ (2*n):=by
         have:(4:Nat) ^ n=2 ^ (2*n):=by rw[pow_mul];norm_num
         omega
       x1 Nat.testBit_lt_two_pow (lt_of_lt_of_le az (rd (by d1) (Nat.le_of_not_lt hm)))
   rcases ab with ⟨k,hk⟩;x1 rA (qk k) (sl hk)
lemma dx {n:Nat} (a b:Fin (4 ^ n)) :
   (ae n a.val*ae n b.val).trace=if a=b then (2 ^ n:ℂ) else 0:=by
 by_cases h:a=b
 . subst h
   rw[sk rfl,b8];simp[Matrix.trace]
 . rw[sl h,b3,Matrix.trace_smul]
   have ab:=ay a.isLt b.isLt;have ak:a.val ^^^ b.val ≠ 0:=by
     intro h0;a1 h;a1 Fin.ext;have:=sm (· ^^^ b.val) h0;simpa [qK] using this
   have ht:=eQ (n:=n) ⟨a.val ^^^ b.val,ab⟩;simp[ak] at ht;simp[ht]
noncomputable def aE (n:Nat) (M:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (a:Fin (4 ^ n)):ℝ :=
 ((M*ae n a.val).trace).re
lemma fW {n:Nat} {M:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
   (hM:M.IsHermitian) (a:Fin (4 ^ n)) :
   (M*ae n a.val).trace=(aE n M a:ℂ):=by
 have ab:star (M*ae n a.val).trace=(M*ae n a.val).trace:=by
   rw[← Matrix.trace_conjTranspose,qG,(bO n a.val).eq,hM.eq,r9]
 a1 Complex.ext
 . simp[aE]
 . have:=sm Complex.im ab
   s1[Complex.star_def,Complex.conj_im] at this;s1[Complex.ofReal_im];linarith
lemma gj {n:Nat} {M:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hM:M.IsHermitian) :
  M=((1 / (2 ^ n:ℂ)) • ∑ a:Fin (4 ^ n),(aE n M a:ℂ) • ae n a.val):=by
 have a0:LinearIndependent ℂ (fun a:Fin (4 ^ n)=>ae n a.val):=by
  rw[Fintype.linearIndependent_iff];intro c hc a;have ab:=sm (fun X=>(X*ae n a.val).trace) hc;s1[r8,rC,qz,ql,
   qB,Matrix.trace_smul,dx,smul_eq_mul] at ab
  s1[mul_ite,so,qL,qk,if_true] at ab;have h2:(2 ^ n:ℂ) ≠ 0:=by p1
  x1 (mul_eq_zero.mp ab).resolve_right h2
 have ax:Fintype.card (Fin (4 ^ n))=Module.finrank ℂ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ):=by
  rw[Fintype.card_fin,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,su];rw[← mul_pow];norm_num
 let ak:=basisOfLinearIndependentOfCardEqFinrank a0 ax;have az:=(ak.sum_repr M).symm;have a2:∀ a:Fin (4 ^ n),ak a=ae n a.val:=by
  intro a;simp[ak,coe_basisOfLinearIndependentOfCardEqFinrank]
 conv_lhs=>rw[az]
 rw[Finset.smul_sum];a1 qj rfl;intro a _;rw[smul_smul,a2 a];congr 1;have ab:(M*ae n a.val).trace=ak.repr M a*(2 ^ n:ℂ):=by
  conv_lhs=>rw[az]
  s1[qz,ql,qB,Matrix.trace_smul,
   smul_eq_mul,a2,dx]
  simp[mul_ite]
 rw[fW hM a] at ab;have h2:(2 ^ n:ℂ) ≠ 0:=by p1
 rw[one_div,eq_comm,inv_mul_eq_iff_eq_mul₀ h2,ab,mul_comm]
lemma jd {n:Nat} {M N:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
  (hM:M.IsHermitian) (hN:N.IsHermitian) :
  ((M*N).trace).re=(1 / (2 ^ n:ℝ))*∑ a:Fin (4 ^ n),aE n M a*aE n N a:=by
 have h1:(M*N).trace=(1 / (2 ^ n:ℂ))*∑ a:Fin (4 ^ n),(aE n M a:ℂ)*(aE n N a:ℂ):=by
  conv_lhs=>rw[gj hM]
  rw[ql,Matrix.trace_smul,smul_eq_mul,qz,qB];congr 1;a1 qj rfl;intro a _;rw[ql,Matrix.trace_smul,smul_eq_mul,r9,fW hN a]
 rw[h1];have ab:((1 / (2 ^ n:ℂ))*∑ a:Fin (4 ^ n),(aE n M a:ℂ)*(aE n N a:ℂ)) =
   (((1 / (2 ^ n:ℝ))*∑ a:Fin (4 ^ n),aE n M a*aE n N a:ℝ):ℂ):=by
  push_cast;rfl
 rw[ab,rY]
lemma gk {n:Nat} (M:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
  aE n M ⟨0,by p1⟩=M.trace.re:=by
 simp[aE,fC]
lemma lq {n:Nat} {ρ:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
  (hH:ρ.IsHermitian) (hTr:ρ.trace=1) :
  ((ρ ^ 2).trace).re =
   (1 / (2 ^ n:ℝ))*(1+∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),(aE n ρ a) ^ 2):=by
 rw[sq,jd hH hH];congr 1;rw[← qs _ _ (qk (⟨0,by p1⟩:Fin (4 ^ n)))];rw[gk,hTr];simp[sq]
end PauliAlgebra
section EquivalenceN3
def pauliToFin4:Pauli ≃ Fin 4 where
 toFun
   | .I=>0
   | .X=>1
   | .Z=>2
   | .Y=>3
 invFun
   | 0=>.I
   | 1=>.X
   | 2=>.Z
   | 3=>.Y
 left_inv p:=by cases p <;> rfl
 right_inv k:=by fin_cases k <;> rfl
lemma i6 (p:Pauli):pauliMatrix p=aQ (pauliToFin4 p):=by
 cases p <;> rfl
def pauliStringToFin64:(Fin 3->Pauli) ≃ Fin 64 where
 toFun p :=
   ⟨((pauliToFin4 (p 0)).val % 2)+2*((pauliToFin4 (p 1)).val % 2)+4*((pauliToFin4 (p 2)).val % 2) +
    8*((pauliToFin4 (p 0)).val / 2)+16*((pauliToFin4 (p 1)).val / 2)+32*((pauliToFin4 (p 2)).val / 2),by
     have h0:=(pauliToFin4 (p 0)).isLt;have h1:=(pauliToFin4 (p 1)).isLt;have h2:=(pauliToFin4 (p 2)).isLt;omega⟩
 invFun a k:=pauliToFin4.symm (ai 3 a.val k.val)
 left_inv p:=by
   funext k;a1 pauliToFin4.injective;s1[qC];a1 Fin.ext;s1[ai];have ak:∀ a0 a1 a2:Nat,a0 < 4->a1 < 4->a2 < 4 ->
       let v:=a0 % 2+2*(a1 % 2)+4*(a2 % 2)+8*(a0 / 2)+16*(a1 / 2)+32*(a2 / 2);(v / 2 ^ 0 % 2+2*(v / 2 ^ (3+0) % 2)=a0) /\
       (v / 2 ^ 1 % 2+2*(v / 2 ^ (3+1) % 2)=a1) /\
       (v / 2 ^ 2 % 2+2*(v / 2 ^ (3+2) % 2)=a2):=by
     intro a0 a1 a2 h0 h1 h2;interval_cases a0 <;> interval_cases a1 <;> interval_cases a2 <;> decide
   have ab:=ak _ _ _ (pauliToFin4 (p 0)).isLt (pauliToFin4 (p 1)).isLt (pauliToFin4 (p 2)).isLt;fin_cases k
   . x1 ab.1
   . x1 ab.2.1
   . x1 ab.2.2
 right_inv a:=by
   a1 Fin.ext
   s1[qC,ai];have ha:a.val < 64:=a.isLt;dsimp;omega
lemma gx (p:Fin 3->Pauli) :
  pauliStringMatrix p=ae 3 (pauliStringToFin64 p).val:=by
 ext x y;s1[pauliStringMatrix,ae,Matrix.of_apply];a1 q7 rfl;intro k _;have hd:ai 3 (pauliStringToFin64 p).val k.val=pauliToFin4 (p k):=by
  have:=congrFun (pauliStringToFin64.left_inv p) k
  x1 (Equiv.symm_apply_eq pauliToFin4).mp this
 rw[hd,i6];rfl
abbrev SignedPauliN (n:Nat):=Bool × Fin (4 ^ n)
def SignedPauliN.toMatrix {n:Nat} (g:SignedPauliN n):Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
 if g.1 then -ae n g.2.val else ae n g.2.val
def aV {n:Nat} (g:Fin n->SignedPauliN n) (a:Fin n->Bool) :
  Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
 (List.ofFn fun i:Fin n=>if a i then (g i).toMatrix else 1).prod
def fy (n:Nat) (g:Fin n->SignedPauliN n):Prop :=
 (∀ i j:Fin n,(g i).toMatrix*(g j).toMatrix=(g j).toMatrix*(g i).toMatrix) /\
 (∀ a:Fin n->Bool,aV g a=1->a=fun _=>false) /\
 (∀ a:Fin n->Bool,aV g a ≠ -1)
noncomputable def aT {n:Nat} (g:Fin n->SignedPauliN n) :
  Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
 (1 / (2 ^ n:ℂ)) • ∑ a:Fin n->Bool,aV g a
def bC (n:Nat):Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :=
 {S | ∃ g:Fin n->SignedPauliN n,fy n g/\S=aT g}
lemma SignedPauliN.toMatrix_herm {n:Nat} (g:SignedPauliN n):(g.toMatrix).IsHermitian:=by
 cases hg:g.1 <;> simp[SignedPauliN.toMatrix,hg,bO,Matrix.IsHermitian.neg]
lemma SignedPauliN.toMatrix_sq {n:Nat} (g:SignedPauliN n):g.toMatrix*g.toMatrix=1:=by
 cases hg:g.1 <;> simp[SignedPauliN.toMatrix,hg,b8]
lemma gS {R:Type*} [Ring R] {l₁ l₂:List R}
   (ab:∀ x ∈ l₁,∀ y ∈ l₂,x*y=y*x) :
   l₁.prod*l₂.prod=l₂.prod*l₁.prod:=by
 induction l₁ with
 | nil=>simp
 | cons a t ih =>
   s1[q6,mul_assoc];rw[ih (fun x hx y hy=>ab x (qH a hx) y hy)];have ha:a*l₂.prod=l₂.prod*a:=by
     have ak:∀ y ∈ l₂,a*y=y*a:=fun y hy=>ab a (List.mem_cons_self ..) y hy;clear ab ih t;induction l₂ with
     | nil=>simp
     | cons b s ihb =>
       s1[q6,← mul_assoc];rw[ak b (List.mem_cons_self ..),mul_assoc,
           ihb (fun y hy=>ak y (qH b hy)),mul_assoc]
   rw[← mul_assoc,ha,mul_assoc]
lemma ji {n:Nat} {g:Fin n->SignedPauliN n}
   (ak:∀ i j,(g i).toMatrix*(g j).toMatrix=(g j).toMatrix*(g i).toMatrix)
   (a b:Fin n->Bool) :
   aV g a*aV g b=aV g (fun i=>xor (a i) (b i)):=by
 unfold aV;have ax:∀ m (f:Fin m->Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
     (∀ i j,f i*f j=f j*f i)->(∀ i,f i*f i=1) ->
     ∀ (u v:Fin m->Bool),
       (List.ofFn fun i=>if u i then f i else 1).prod *
       (List.ofFn fun i=>if v i then f i else 1).prod =
       (List.ofFn fun i=>if xor (u i) (v i) then f i else 1).prod:=by
   intro m;induction m with
   | zero=>intro _ _ _ _ _;simp
   | succ m ih =>
     intro f az ab u v;s1[List.ofFn_succ,q6];have a0:(List.ofFn fun i:Fin m=>if u i.succ then f i.succ else 1).prod *
         (if v 0 then f 0 else 1) =
         (if v 0 then f 0 else 1) *
         (List.ofFn fun i:Fin m=>if u i.succ then f i.succ else 1).prod:=by
       have h:=gS
         (l₁:=List.ofFn fun i:Fin m=>if u i.succ then f i.succ else 1)
         (l₂:=[if v 0 then f 0 else 1])
         (by
           intro x hx y hy;s1[List.mem_ofFn,List.mem_singleton] at hx hy;rcases hx with ⟨i,rfl⟩;subst hy;cases u i.succ <;> cases v 0 <;> simp[az])
       simpa using h
     calc ((if u 0 then f 0 else 1)*(List.ofFn fun i:Fin m=>if u i.succ then f i.succ else 1).prod) *
           ((if v 0 then f 0 else 1)*(List.ofFn fun i:Fin m=>if v i.succ then f i.succ else 1).prod)
         = (if u 0 then f 0 else 1)*(((List.ofFn fun i:Fin m=>if u i.succ then f i.succ else 1).prod) *
             (if v 0 then f 0 else 1))*(List.ofFn fun i:Fin m=>if v i.succ then f i.succ else 1).prod:=by
               s1[mul_assoc]
       _ = ((if u 0 then f 0 else 1)*(if v 0 then f 0 else 1)) *
           ((List.ofFn fun i:Fin m=>if u i.succ then f i.succ else 1).prod *
             (List.ofFn fun i:Fin m=>if v i.succ then f i.succ else 1).prod):=by
               rw[a0];s1[mul_assoc]
       _ = (if xor (u 0) (v 0) then f 0 else 1) *
           (List.ofFn fun i:Fin m=>if xor (u i.succ) (v i.succ) then f i.succ else 1).prod:=by
               rw[ih (fun i=>f i.succ) (fun i j=>az i.succ j.succ) (fun i=>ab i.succ)];cases u 0 <;> cases v 0 <;> simp[ab]
 x1 ax n (fun i=>(g i).toMatrix) ak (fun i=>(g i).toMatrix_sq) a b
lemma i2 {n:Nat} {g:Fin n->SignedPauliN n}
   (ab:∀ i j,(g i).toMatrix*(g j).toMatrix=(g j).toMatrix*(g i).toMatrix)
   (a:Fin n->Bool) :
   (aV g a).IsHermitian:=by
 unfold aV;have ak:∀ m (f:Fin m->Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
     (∀ i j,f i*f j=f j*f i)->(∀ i,(f i).IsHermitian) ->
     ∀ u:Fin m->Bool,((List.ofFn fun i=>if u i then f i else 1).prod).IsHermitian:=by
   intro m;induction m with
   | zero=>intro _ _ _ _;simp[Matrix.IsHermitian]
   | succ m ih =>
     intro f hc hh u;rw[Matrix.IsHermitian];s1[List.ofFn_succ,q6,qG];rw[(ih (fun i=>f i.succ) (fun i j=>hc i.succ j.succ) (fun i=>hh i.succ) (fun i=>u i.succ)).eq];have h0:(if u 0 then f 0 else 1)ᴴ=if u 0 then f 0 else 1:=by
       cases u 0 <;> simp[(hh 0).eq]
     rw[h0];have h:=gS
       (l₁:=List.ofFn fun i:Fin m=>if u i.succ then f i.succ else 1)
       (l₂:=[if u 0 then f 0 else 1])
       (by
         intro x hx y hy;s1[List.mem_ofFn,List.mem_singleton] at hx hy;rcases hx with ⟨i,rfl⟩;subst hy;cases u i.succ <;> cases u 0 <;> simp[hc])
     simpa using h
 x1 ak n (fun i=>(g i).toMatrix) ab (fun i=>(g i).toMatrix_herm) a
lemma gR {n:Nat} {g:Fin n->SignedPauliN n}
   (az:∀ i j,(g i).toMatrix*(g j).toMatrix=(g j).toMatrix*(g i).toMatrix)
   (a:Fin n->Bool) :
   ∃ (c:ℂ) (idx:Fin (4 ^ n)),(c=1 ∨ c=-1)/\aV g a=c • ae n idx.val:=by
 have a0:∀ l:List (SignedPauliN n),
     ∃ (e:Nat) (idx:Fin (4 ^ n)),(l.map SignedPauliN.toMatrix).prod=b6 e • ae n idx.val:=by
   intro l;induction l with
   | nil=>x1 ⟨0,⟨0,by p1⟩,by simp[n8,fC]⟩
   | cons x xs ih =>
     rcases ih with ⟨e,idx,hxs⟩;s1[qV,q6,hxs];have a2:=ay x.2.isLt idx.isLt;cases hx:x.1
     . e1 ⟨e+ah n x.2.val idx.val,⟨x.2.val ^^^ idx.val,a2⟩,?_⟩
       simp[SignedPauliN.toMatrix,hx,b3,smul_smul,e7]
     . e1 ⟨e+ah n x.2.val idx.val+2,⟨x.2.val ^^^ idx.val,a2⟩,?_⟩
       s1[SignedPauliN.toMatrix,hx,if_true,rl,qo,b3];rw[e7,e7,pY];ext i j;simp;ring
 have ab:aV g a=((List.ofFn fun i=>if a i then g i else (false,⟨0,by p1⟩)).map SignedPauliN.toMatrix).prod:=by
   unfold aV;rw[rZ];congr 1;a1 rm <;> s1[r0,rS,rk];intro i _ _;cases a ⟨i,by o1⟩ <;> simp[SignedPauliN.toMatrix,fC]
 rw[ab];rcases a0 _ with ⟨e,idx,heq⟩;e1 ⟨b6 e,idx,?_,heq⟩;have hH:=i2 az a;rw[ab,heq] at hH;have ak:star (b6 e) • ae n idx.val=b6 e • ae n idx.val:=by
   have:=hH.eq
   rw[qP,(bO n idx.val).eq] at this;x1 this
 have ax:star (b6 e)=b6 e:=by
   have:=sm (fun M=>(M*ae n idx.val).trace) ak
   s1[ql,Matrix.trace_smul,smul_eq_mul,b8,qR,
     Fintype.card_fin,rh,qS] at this
   have h2:(2 ^ n:ℂ) ≠ 0:=by p1
   x1 mul_right_cancel₀ h2 this
 unfold b6 at ax ⊢;have hm:e % 4 < 4:=qp _ (by d1);interval_cases (e % 4)
 . left;rfl
 . exfalso;simp at ax;have:=sm Complex.im ax;norm_num at this
 . right;rfl
 . exfalso;simp at ax;have:=sm Complex.im ax;norm_num at this
lemma d0 {n:Nat} {g:Fin n->SignedPauliN n} (hg:fy n g) :
   (aT g).IsHermitian /\
   aT g*aT g=aT g /\
   (aT g).trace=1 /\
   (∀ i:Fin n,(g i).toMatrix*aT g=aT g):=by
 rcases hg with ⟨hcomm,hind,hneg⟩;have h1:(aT g).IsHermitian:=by
   unfold aT;rw[Matrix.IsHermitian,qP,Matrix.conjTranspose_sum];have hc:star (1 / (2 ^ n:ℂ))=1 / (2 ^ n:ℂ):=by simp
   rw[hc];congr 1;a1 qj rfl;intro a _;x1 (i2 hcomm a).eq
 have ab:∀ i:Fin n,(g i).toMatrix*aT g=aT g:=by
   intro i;unfold aT;rw[qo,qu];congr 1;have br:(g i).toMatrix=aV g (fun j=>decide (j=i)):=by
     unfold aV;have bc:∀ m (f:Fin m->Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (k:Fin m),
         (List.ofFn fun j=>if decide (j=k) then f j else 1).prod=f k:=by
       intro m;induction m with
       | zero=>intro _ k;x1 Fin.elim0 k
       | succ m ih =>
         intro f k;rw[List.ofFn_succ,q6];e1 Fin.cases ?_ ?_ k
         . s1[decide_true,if_true]
           have az:(List.ofFn fun j:Fin m=>if decide (j.succ=0) then f j.succ else 1).prod=1:=by
             have:(List.ofFn fun j:Fin m=>if decide (j.succ=0) then f j.succ else 1) =
                 List.replicate m 1:=by
               a1 rm <;> simp[Fin.succ_ne_zero]
             rw[this,List.prod_replicate,one_pow]
           rw[az,su]
         . intro k'
           have bs:(0:Fin (m+1)) ≠ k'.succ:=Ne.symm (Fin.succ_ne_zero k');have bi:(if decide ((0:Fin (m+1))=k'.succ) then f 0 else 1)=1:=sl (by simpa using bs)
           rw[bi,sv];have a0:(fun j:Fin m=>if decide (j.succ=k'.succ) then f j.succ else 1) =
               (fun j:Fin m=>if decide (j=k') then f j.succ else 1):=by
             funext j;simp
           rw[a0];x1 ih (fun j=>f j.succ) k'
     x1 (bc n (fun j=>(g j).toMatrix) i).symm
   rw[br];let e:(Fin n->Bool) ≃ (Fin n->Bool) :=
     { toFun:=fun a j=>xor (decide (j=i)) (a j)
       invFun:=fun a j=>xor (decide (j=i)) (a j)
       left_inv:=fun a=>by funext j;simp
       right_inv:=fun a=>by funext j;simp }
   e1 Fintype.sum_equiv e _ _ fun a=>?_
   x1 ji hcomm _ a
 have h2:aT g*aT g=aT g:=by
   unfold aT;rw[ql,qo,smul_smul,qz];have ak:∀ a:Fin n->Bool,
       aV g a*(∑ b:Fin n->Bool,aV g b)=∑ b:Fin n->Bool,aV g b:=by
     intro a;rw[qu];let e:(Fin n->Bool) ≃ (Fin n->Bool) :=
       { toFun:=fun b j=>xor (a j) (b j)
         invFun:=fun b j=>xor (a j) (b j)
         left_inv:=fun b=>by funext j;simp
         right_inv:=fun b=>by funext j;simp }
     x1 Fintype.sum_equiv e _ _ fun b=>ji hcomm a b
   simp_rw [ak,rK,q3,Fintype.card_fun,Fintype.card_bool,
     Fintype.card_fin]
   have bk:(2 ^ n) • (∑ b:Fin n->Bool,aV g b) =
       ((2 ^ n:ℕ):ℂ) • (∑ b:Fin n->Bool,aV g b):=by
     ext i j;simp
   rw[bk,smul_smul];congr 1;have ax:(2 ^ n:ℂ) ≠ 0:=by p1
   push_cast;field_simp [ax]
 have h3:(aT g).trace=1:=by
   unfold aT;rw[Matrix.trace_smul,qB,smul_eq_mul];have a2:∀ a:Fin n->Bool,
       (aV g a).trace=if a=(fun _=>false) then (2 ^ n:ℂ) else 0:=by
     intro a;by_cases ha:a=(fun _=>false)
     . subst ha
       have bx:aV g (fun _=>false)=1:=by
         unfold aV;have:(List.ofFn fun i:Fin n=>if false=true then (g i).toMatrix else (1:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) =
             List.replicate n 1:=by
           a1 rm <;> simp
         rw[this,List.prod_replicate,one_pow]
       rw[sk rfl,bx];simp[Matrix.trace]
     . rw[sl ha]
       rcases gR hcomm a with ⟨c,idx,hc,heq⟩;rw[heq,Matrix.trace_smul,eQ];have bm:idx.val ≠ 0:=by
         intro h0;rw[h0,fC] at heq;rcases hc with rfl | rfl
         . simp at heq;x1 ha (hind a heq)
         . simp at heq;x1 hneg a heq
       simp[bm]
   simp_rw [a2];s1[qL,qk,if_true];have ax:(2 ^ n:ℂ) ≠ 0:=by p1
   field_simp [ax]
 x1 ⟨h1,h2,h3,ab⟩
lemma dL {m:Type*} [Fintype m] [DecidableEq m]
  {A:Matrix m m ℂ} (hH:A.IsHermitian) (hTr:(A*A).trace=0):A=0:=by
 have ak:∑ i:m,∑ j:m,Complex.normSq (A i j)=0:=by
  have ax:=sm Complex.re hTr;s1[Matrix.trace,Matrix.diag,Matrix.mul_apply,rn,rq] at ax;rw[← ax];a1 qj rfl;intro i _;a1 qj rfl;intro j _;have ab:A j i=star (A i j):=by
   have:=congrFun (congrFun hH.eq j) i
   simpa [Matrix.conjTranspose_apply] using this.symm
  rw[ab];simp[Complex.normSq_apply]
 ext i j;have az:∀ x:m,0<=∑ y:m,Complex.normSq (A x y) :=
  fun x=>ri fun y _=>rJ _
 have hi:∑ y:m,Complex.normSq (A i y)=0 :=
  (rG (fun x _=>az x)).mp ak i (qk i)
 have ab:Complex.normSq (A i j)=0 :=
  (rG (fun y _=>rJ _)).mp hi j (qk j)
 x1 Complex.normSq_eq_zero.mp ab
lemma ch:bC 3=stabilizerProjectors:=by
 let br:HermitianPauli ≃ SignedPauliN 3 :=
   { toFun:=fun g=>(match g.sign with | .pos=>false | .neg=>true,pauliStringToFin64 g.string)
     invFun:=fun g=>⟨if g.1 then .neg else .pos,pauliStringToFin64.symm g.2⟩
     left_inv:=fun g=>by cases g with | mk s p=>cases s <;> simp
     right_inv:=fun g=>by rcases g with ⟨b,a⟩;cases b <;> simp }
 have ca:∀ g:HermitianPauli,g.toMatrix=(br g).toMatrix:=by
   intro g;cases g with | mk s p=>cases s <;> simp[HermitianPauli.toMatrix,SignedPauliN.toMatrix,br,gx]
 have b0:∀ (g:Fin 3->HermitianPauli) (a:Fin 3->Bool),
     pauliProd g a=aV (fun i=>br (g i)) a:=by
   intro g a;simp[pauliProd,aV,List.ofFn_succ,ca,mul_assoc]
 ext S;constructor
 . rintro ⟨g,hg,rfl⟩
   let g':Fin 3->HermitianPauli:=fun i=>br.symm (g i);have cp:(fun i=>br (g' i))=g:=by funext i;simp[g']
   have hg':IsStabilizerGenerators g':=by
     rcases hg with ⟨hc,hi,hn⟩;e1 ⟨fun i j=>?_,fun a ha=>?_,fun a ha=>?_⟩
     . simpa [ca,g'] using hc i j
     . x1 hi a (by simpa [b0,cp] using ha)
     . x1 hn a (by simpa [b0,cp] using ha)
   rcases d0 hg with ⟨hH,hsq,htr,hfix⟩;have c0:aT g ≠ 0:=by intro h0;rw[h0,rC] at htr;x1 zero_ne_one htr
   have c1:∃ j:Fin 8,(fun i=>aT g i j) ≠ 0:=by
     by_contra hall;push Not at hall;a1 c0;ext i j;x1 congrFun (hall j) i
   rcases c1 with ⟨j,hj⟩;let v:Fin 8->ℂ:=fun i=>aT g i j;have a2:0 < ∑ i:Fin 8,Complex.normSq (v i):=by
     e1 lt_of_le_of_ne (ri fun i _=>rJ _) ?_
     intro h0;a1 hj;funext i;x1 Complex.normSq_eq_zero.mp ((rG (fun k _=>rJ _)).mp h0.symm i (qk i))
   let r:ℝ:=Real.sqrt (∑ i:Fin 8,Complex.normSq (v i));have bs:0 < r:=Real.sqrt_pos.mpr a2;let ψ:Fin 8->ℂ:=fun i=>((1 / r:ℝ):ℂ)*v i;have hψ_unit:dotProduct (star ψ) ψ=1:=by
     have b1:∀ i:Fin 8,(star ψ) i*ψ i=(((1 / r ^ 2:ℝ)*Complex.normSq (v i):ℝ):ℂ):=by
       intro i;s1[Pi.star_apply,ψ,star_mul',Complex.star_def,Complex.conj_ofReal];have c2:(starRingEnd ℂ) (v i)*v i=(Complex.normSq (v i):ℂ):=by
         rw[mul_comm,Complex.mul_conj]
       calc ((1 / r:ℝ):ℂ)*(starRingEnd ℂ) (v i)*(((1 / r:ℝ):ℂ)*v i)
           = ((1 / r:ℝ):ℂ)*((1 / r:ℝ):ℂ)*((starRingEnd ℂ) (v i)*v i):=by ring
         _ = (((1 / r ^ 2:ℝ)*Complex.normSq (v i):ℝ):ℂ):=by rw[c2];push_cast;ring
     unfold dotProduct;simp_rw [b1];rw[← rQ,← qu];have da:r ^ 2=∑ i:Fin 8,Complex.normSq (v i):=Real.sq_sqrt (le_of_lt a2);rw[← da];have b2:r ^ 2 ≠ 0:=by p1
     have h1:(1 / r ^ 2:ℝ)*r ^ 2=1:=by field_simp [b2]
     x1 (sm ((↑):ℝ->ℂ) h1).trans Complex.ofReal_one
   have hψ_fix:∀ i:Fin 3,(g' i).toMatrix.mulVec ψ=ψ:=by
     intro i;rw[ca,show br (g' i)=g i by simp[g']]
     funext k;s1[Matrix.mulVec,dotProduct,ψ];have bc:∑ l:Fin 8,(g i).toMatrix k l*v l=v k:=by
       have:=congrFun (congrFun (hfix i) k) j
       simpa [Matrix.mul_apply,v] using this
     calc ∑ l:Fin 8,(g i).toMatrix k l*(((1 / r:ℝ):ℂ)*v l)
         = ((1 / r:ℝ):ℂ)*∑ l:Fin 8,(g i).toMatrix k l*v l:=by
           rw[qu];a1 qj rfl;intro l _;ring
       _ = ((1 / r:ℝ):ℂ)*v k:=by rw[bc]
   have bx:aT g=ketBra ψ:=by
     have hPψ:(aT g).mulVec ψ=ψ:=by
       funext k;s1[Matrix.mulVec,dotProduct,ψ];have bc:∑ l:Fin 8,aT g k l*v l=v k:=by
         have:=congrFun (congrFun hsq k) j
         simpa [Matrix.mul_apply,v] using this
       calc ∑ l:Fin 8,aT g k l*(((1 / r:ℝ):ℂ)*v l)
           = ((1 / r:ℝ):ℂ)*∑ l:Fin 8,aT g k l*v l:=by
             rw[qu];a1 qj rfl;intro l _;ring
         _ = ((1 / r:ℝ):ℂ)*v k:=by rw[bc]
     have ab:(ketBra ψ).IsHermitian:=by
       ext a b;simp[ketBra,Matrix.conjTranspose_apply,mul_comm]
     have az:ketBra ψ*ketBra ψ=ketBra ψ:=by
       ext a b;s1[Matrix.mul_apply,ketBra,Matrix.of_apply]
       calc ∑ k:Fin 8,ψ a*star (ψ k)*(ψ k*star (ψ b))
           = ψ a*star (ψ b)*(dotProduct (star ψ) ψ):=by
             s1[dotProduct,Pi.star_apply,qu];a1 qj rfl;intro k _;ring
         _ = ψ a*star (ψ b):=by rw[hψ_unit,su]
     have a0:(ketBra ψ).trace=1:=by
       s1[Matrix.trace,Matrix.diag,ketBra,Matrix.of_apply];have:∑ i:Fin 8,ψ i*star (ψ i)=dotProduct (star ψ) ψ:=by
         s1[dotProduct,Pi.star_apply];a1 qj rfl;intro i _;ring
       rw[this,hψ_unit]
     have bi:aT g*ketBra ψ=ketBra ψ:=by
       ext a b;s1[Matrix.mul_apply,ketBra,Matrix.of_apply];have bz:∑ k:Fin 8,aT g a k*ψ k=ψ a:=congrFun hPψ a
       calc ∑ k:Fin 8,aT g a k*(ψ k*star (ψ b))
           = (∑ k:Fin 8,aT g a k*ψ k)*star (ψ b):=by
             rw[qz];a1 qj rfl;intro k _;ring
         _ = ψ a*star (ψ b):=by rw[bz]
     have bk:ketBra ψ*aT g=ketBra ψ:=by
       have:=sm Matrix.conjTranspose bi
       rw[qG,hH.eq,ab.eq] at this;x1 this
     have ax:(aT g - ketBra ψ).IsHermitian:=hH.sub ab;have ak:((aT g - ketBra ψ)*(aT g - ketBra ψ)).trace=0:=by
       have bm:(aT g - ketBra ψ)*(aT g - ketBra ψ)=aT g - ketBra ψ:=by
         rw[mul_sub,sub_mul,sub_mul,hsq,bi,bk,az];abel
       rw[bm,Matrix.trace_sub,htr,a0,sub_self]
     x1 sub_eq_zero.mp (dL ax ak)
   x1 ⟨g',ψ,hg',hψ_unit,hψ_fix,bx⟩
 . rintro ⟨g',ψ,hg',hψ_unit,hψ_fix,rfl⟩
   let g:Fin 3->SignedPauliN 3:=fun i=>br (g' i);have hg:fy 3 g:=by
     rcases hg' with ⟨hc,hi,hn⟩;e1 ⟨fun i j=>?_,fun a ha=>?_,fun a ha=>?_⟩
     . simpa [g,ca] using hc i j
     . x1 hi a (by simpa [g,b0] using ha)
     . x1 hn a (by simpa [g,b0] using ha)
   e1 ⟨g,hg,?_⟩
   rcases d0 hg with ⟨hH,hsq,htr,_⟩;have hPψ:(aT g).mulVec ψ=ψ:=by
     have db:∀ a:Fin 3->Bool,(aV g a).mulVec ψ=ψ:=by
       intro a;rw[← b0 g' a];unfold pauliProd;have hs:∀ i:Fin 3,(if a i then (g' i).toMatrix else 1).mulVec ψ=ψ:=by
         intro i;cases a i <;> simp[hψ_fix i]
       rw[← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hs 2,hs 1,hs 0]
     unfold aT;rw[Matrix.smul_mulVec,Matrix.sum_mulVec];simp_rw [db];s1[rK,q3,Fintype.card_fun,Fintype.card_bool,
       Fintype.card_fin,nsmul_eq_mul]
     funext k;simp[Pi.smul_apply];ring
   have ab:(ketBra ψ).IsHermitian:=by
     ext a b;simp[ketBra,Matrix.conjTranspose_apply,mul_comm]
   have az:ketBra ψ*ketBra ψ=ketBra ψ:=by
     ext a b;s1[Matrix.mul_apply,ketBra,Matrix.of_apply]
     calc ∑ k:Fin 8,ψ a*star (ψ k)*(ψ k*star (ψ b))
         = ψ a*star (ψ b)*(dotProduct (star ψ) ψ):=by
           s1[dotProduct,Pi.star_apply,qu];a1 qj rfl;intro k _;ring
       _ = ψ a*star (ψ b):=by rw[hψ_unit,su]
   have a0:(ketBra ψ).trace=1:=by
     s1[Matrix.trace,Matrix.diag,ketBra,Matrix.of_apply];have:∑ i:Fin 8,ψ i*star (ψ i)=dotProduct (star ψ) ψ:=by
       s1[dotProduct,Pi.star_apply];a1 qj rfl;intro i _;ring
     rw[this,hψ_unit]
   have bi:aT g*ketBra ψ=ketBra ψ:=by
     ext a b;s1[Matrix.mul_apply,ketBra,Matrix.of_apply];have bz:∑ k:Fin 8,aT g a k*ψ k=ψ a:=congrFun hPψ a
     calc ∑ k:Fin 8,aT g a k*(ψ k*star (ψ b))
         = (∑ k:Fin 8,aT g a k*ψ k)*star (ψ b):=by
           rw[qz];a1 qj rfl;intro k _;ring
       _ = ψ a*star (ψ b):=by rw[bz]
   have bk:ketBra ψ*aT g=ketBra ψ:=by
     have:=sm Matrix.conjTranspose bi
     rw[qG,hH.eq,ab.eq] at this;x1 this
   have ax:(aT g - ketBra ψ).IsHermitian:=hH.sub ab;have ak:((aT g - ketBra ψ)*(aT g - ketBra ψ)).trace=0:=by
     have bm:(aT g - ketBra ψ)*(aT g - ketBra ψ)=aT g - ketBra ψ:=by
       rw[mul_sub,sub_mul,sub_mul,hsq,bi,bk,az];abel
     rw[bm,Matrix.trace_sub,htr,a0,sub_self]
   x1 (sub_eq_zero.mp (dL ax ak)).symm
lemma stabilizerProjectors_finite:stabilizerProjectors.Finite:=by
 rw[← ch];e1 (Set.finite_range (aT (n:=3))).subset ?_;rintro S ⟨g,_,rfl⟩;x1 ⟨g,rfl⟩
end EquivalenceN3
section CliffordGroup
def cf {α:Type*} (p:α × Bool):α × Bool:=(p.1,!p.2)
def b9 (n:Nat):Subgroup (Equiv.Perm (Fin (4 ^ n) × Bool)) where
 carrier:={σ | (∀ b,σ (⟨0,by p1⟩,b)=(⟨0,by p1⟩,b)) /\
                 (∀ p,σ (cf p)=cf (σ p))}
 mul_mem':=by
   rintro σ τ ⟨hσ0,hσf⟩ ⟨hτ0,hτf⟩
   x1 ⟨fun b=>by s1[Equiv.Perm.coe_mul,rk,hτ0,hσ0],
          fun p=>by s1[Equiv.Perm.coe_mul,rk,hτf,hσf]⟩
 one_mem':=⟨fun _=>rfl,fun _=>rfl⟩
 inv_mem':=by
   rintro σ ⟨hσ0,hσf⟩
   e1 ⟨fun b=>?_,fun p=>?_⟩
   . a1 σ.injective
     change σ (σ.symm (⟨0,by p1⟩,b))=σ (⟨0,by p1⟩,b);rw[qC,hσ0]
   . a1 σ.injective
     change σ (σ.symm (cf p))=σ (cf (σ.symm p));rw[qC,hσf,qC]
noncomputable instance (n:Nat):Fintype (b9 n):=by
 classical x1 Subtype.fintype _
def as {n:Nat} (σ:b9 n) (y:Fin (4 ^ n)->ℝ):Fin (4 ^ n)->ℝ :=
 fun a =>
  let p:=σ.val (a,false);if p.2 then -y p.1 else y p.1
lemma lE {n:Nat} (σ τ:b9 n) (y:Fin (4 ^ n)->ℝ) :
   as (σ*τ) y=as τ (as σ y):=by
 funext a;have ab:(σ*τ).val (a,false)=σ.val (τ.val (a,false)):=rfl;s1[as,ab];generalize hp:τ.val (a,false)=p;rcases p with ⟨a1,b1⟩;cases b1
 . s1[qm,↓reduceIte]
 . have ak:(a1,false)=cf (a1,true):=rfl
   s1[↓reduceIte,ak,σ.2.2 (a1,true)];generalize hq:σ.val (a1,true)=q;rcases q with ⟨a2,b2⟩;cases b2 <;> simp[cf]
def fP (n:Nat) (v:Fin (4 ^ n)):Equiv.Perm (Fin (4 ^ n) × Bool) where
 toFun p:=(p.1,xor p.2 (ad n v.val p.1.val))
 invFun p:=(p.1,xor p.2 (ad n v.val p.1.val))
 left_inv p:=by ext <;> simp
 right_inv p:=by ext <;> simp
lemma dM (n v:Nat):ad n v 0=false:=by
 rw[bw];simp[dd,dm]
def e5 (n:Nat) (v:Fin (4 ^ n)):b9 n :=
 ⟨fP n v,by
   e1 ⟨fun b=>?_,fun p=>?_⟩
   . simp[fP,dM]
   . s1[fP,cf,Equiv.coe_fn_mk,Prod.mk.injEq,true_and]
     cases p.2 <;> cases ad n v.val p.1.val <;> rfl⟩
lemma eV {n:Nat} (v a:Fin (4 ^ n)) :
   (aM n v.val a.val).1 < 4 ^ n:=by
 unfold aM;split_ifs
 . x1 ay a.isLt v.isLt
 . x1 a.isLt
lemma df (n v:Nat):ad n v v=false:=by
 rw[bw];simp[dm]
lemma bX (n v a:Nat):ad n v (a ^^^ v)=ad n v a:=by
 rw[bw,bw];congr 1;congr 1;a1 qj rfl;intro k _;rw[fQ];set x:=(ai n v k.val).val;set y:=(ai n a k.val).val;have hx:x < 4:=(ai n v k.val).isLt;have hy:y < 4:=(ai n a k.val).isLt;interval_cases x <;> interval_cases y <;> decide
lemma gr (n v a:Nat) (hs:ad n v a=true) :
   ((1+ah n v a) % 4 == 2)=!((1+ah n v (a ^^^ v)) % 4 == 2):=by
 have h1:=b3 n v a;have h2:=b3 n v (a ^^^ v);have bk:ae n v*(ae n v*ae n a)=ae n a:=by
   rw[← Matrix.mul_assoc,b8,qy]
 rw[h1,qo,qI v a,h2,smul_smul,← e7] at bk;have bm:v ^^^ (a ^^^ v)=a:=by rw[qI v (a ^^^ v),qK,qM,rv]
 rw[bm] at bk;have br:=sm (fun M=>(M*ae n a).trace) bk;s1[ql,Matrix.trace_smul,smul_eq_mul,b8,qR,
   Fintype.card_fin,rh,qS] at br
 have bs:(2 ^ n:ℂ) ≠ 0:=by p1
 have bx:b6 (ah n v a+ah n v (a ^^^ v))=1 :=
   mul_right_cancel₀ bs (by simpa using br)
 have bz:(ae n v*ae n a)ᴴ=-(ae n v*ae n a):=by
   rw[qG,(bO n v).eq,(bO n a).eq];have hc:=bN n v a;s1[hs,↓reduceIte,neg_smul,sD] at hc;rw[hc,neg_neg]
 rw[b3,qP,(bO n (v ^^^ a)).eq] at bz;have ak:=sm (fun M=>(M*ae n (v ^^^ a)).trace) bz;s1[ql,rl,rx,Matrix.trace_smul,smul_eq_mul,
   b8,qR,Fintype.card_fin,rh,qS] at ak
 have ab:star (b6 (ah n v a))=-b6 (ah n v a) :=
   mul_right_cancel₀ bs (by simpa [neg_mul] using ak)
 have b0:ah n v a % 4=1 ∨ ah n v a % 4=3:=by
   unfold b6 at ab;have hm:=qp (ah n v a) (by d1:0 < 4);interval_cases (ah n v a % 4)
   . exfalso;simp at ab;norm_num at ab
   . left;rfl
   . exfalso;simp at ab;norm_num at ab
   . right;rfl
 have a2:(ah n v a+ah n v (a ^^^ v)) % 4=0:=by
   unfold b6 at bx;have hm:=qp (ah n v a+ah n v (a ^^^ v)) (by d1:0 < 4);interval_cases ((ah n v a+ah n v (a ^^^ v)) % 4)
   . rfl
   . exfalso;have:=sm Complex.re bx;norm_num at this
   . exfalso;have:=sm Complex.re bx;norm_num at this
   . exfalso;have:=sm Complex.re bx;norm_num at this
 have bc:(1+ah n v a) % 4=2 ↔ ah n v a % 4=1:=by o1
 have bi:(1+ah n v (a ^^^ v)) % 4=2 ↔ ah n v (a ^^^ v) % 4=1:=by o1
 rcases b0 with h1 | h3
 . have h2':ah n v (a ^^^ v) % 4=3:=by o1
   have az:(1+ah n v a) % 4=2:=bc.mpr h1;have a0:(1+ah n v (a ^^^ v)) % 4 ≠ 2:=fun hh=>by have:=bi.mp hh;omega
   simp[az,a0]
 . have h2':ah n v (a ^^^ v) % 4=1:=by o1
   have az:(1+ah n v a) % 4 ≠ 2:=fun hh=>by have:=bc.mp hh;omega
   have a0:(1+ah n v (a ^^^ v)) % 4=2:=bi.mpr h2';simp[az,a0]
def c3 (n:Nat) (v:Fin (4 ^ n)):Equiv.Perm (Fin (4 ^ n) × Bool) where
 toFun p :=
   let r:=aM n v.val p.1.val;(⟨r.1,eV v p.1⟩,xor p.2 r.2)
 invFun p :=
   let r:=aM n v.val p.1.val;(⟨r.1,eV v p.1⟩,xor p.2 (if ad n v.val p.1.val then !r.2 else false))
 left_inv p:=by
   ext
   . dsimp only [aM]
     by_cases h1:ad n v.val p.1.val=true
     . have h2:ad n v.val (p.1.val ^^^ v.val)=true:=by rw[bX];x1 h1
       simp[h1,h2]
     . simp[h1]
   . dsimp only [aM]
     by_cases h1:ad n v.val p.1.val=true
     . have h2:ad n v.val (p.1.val ^^^ v.val)=true:=by rw[bX];x1 h1
       have hp:=gr n v.val p.1.val h1;s1[h1,h2,↓reduceIte];rw[← hp];cases p.2 <;> cases ((1+ah n v.val p.1.val) % 4 == 2) <;> rfl
     . simp[h1]
 right_inv p:=by
   ext
   . dsimp only [aM]
     by_cases h1:ad n v.val p.1.val=true
     . have h2:ad n v.val (p.1.val ^^^ v.val)=true:=by rw[bX];x1 h1
       simp[h1,h2]
     . simp[h1]
   . dsimp only [aM]
     by_cases h1:ad n v.val p.1.val=true
     . have h2:ad n v.val (p.1.val ^^^ v.val)=true:=by rw[bX];x1 h1
       have hp:=gr n v.val p.1.val h1;s1[h1,h2,↓reduceIte];rw[hp];cases p.2 <;> cases ((1+ah n v.val (p.1.val ^^^ v.val)) % 4 == 2) <;> rfl
     . simp[h1]
def ba (n:Nat) (v:Fin (4 ^ n)):b9 n :=
 ⟨c3 n v,by
   e1 ⟨fun b=>?_,fun p=>?_⟩
   . ext <;> simp[c3,aM,dM]
   . ext
     . simp[c3,cf]
     . s1[c3,cf,Equiv.coe_fn_mk]
       cases p.2 <;> cases (aM n v.val p.1.val).2 <;> rfl⟩
def eI (n:Nat):Subgroup (b9 n) :=
 Subgroup.closure (Set.range (e5 n) ∪ Set.range (ba n))
noncomputable instance (n:Nat):Fintype (eI n):=by
 classical x1 Subtype.fintype _
def bV {n:Nat} (U:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (σ:b9 n):Prop :=
 U*Uᴴ=1/\Uᴴ*U=1 /\
 ∀ a:Fin (4 ^ n),
  let p:=σ.val (a,false);U*ae n a.val*Uᴴ=(if p.2 then (-1:ℂ) else 1) • ae n p.1.val
lemma lt (n:Nat) (v:Fin (4 ^ n)) :
   bV (ae n v.val) (e5 n v):=by
 e1 ⟨?_,?_,fun a=>?_⟩
 . rw[(bO n v.val).eq,b8]
 . rw[(bO n v.val).eq,b8]
 . rw[(bO n v.val).eq]
   s1[e5,fP,Equiv.coe_fn_mk,rR];rw[bN n v.val a.val,ql,Matrix.mul_assoc,b8,qT]
noncomputable def bB (n:Nat) (v:Fin (4 ^ n)) :
  Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
 ((1 / Real.sqrt 2:ℝ):ℂ) • ((1:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)+Complex.I • ae n v.val)
lemma ce (n:Nat) (v:Fin (4 ^ n)) :
   bV (bB n v) (ba n v):=by
 have bm:((1 / Real.sqrt 2:ℝ):ℂ)*((1 / Real.sqrt 2:ℝ):ℂ)=(1 / 2:ℂ):=by
   have:(Real.sqrt 2) ^ 2=2:=Real.sq_sqrt (by n1)
   norm_cast;rw[one_div,← mul_inv,← sq,this];norm_num
 have a2:(bB n v)ᴴ =
     ((1 / Real.sqrt 2:ℝ):ℂ) • ((1:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) - Complex.I • ae n v.val):=by
   unfold bB;rw[qP,Matrix.conjTranspose_add,Matrix.conjTranspose_one,
       qP,(bO n v.val).eq]
   simp[sub_eq_add_neg]
 have ak:bB n v*(bB n v)ᴴ=1:=by
   rw[a2];unfold bB;rw[ql,qo,smul_smul,bm];rw[add_mul,mul_sub,mul_sub,sv,su,ql,qo,
       qo,smul_smul,qy,Complex.I_mul_I,b8]
   ext i j;simp;ring
 have ax:(bB n v)ᴴ*bB n v=1:=by
   rw[a2];unfold bB;rw[ql,qo,smul_smul,bm];rw[sub_mul,mul_add,mul_add,sv,su,ql,qo,
       qo,smul_smul,qy,Complex.I_mul_I,b8]
   ext i j;simp;ring
 e1 ⟨ak,ax,fun a=>?_⟩
 s1[ba,c3,Equiv.coe_fn_mk,rR];by_cases hs:ad n v.val a.val=true
 . s1[aM,hs,↓reduceIte]
   rw[a2];unfold bB;have bc:ae n v.val*ae n a.val=-(ae n a.val*ae n v.val):=by
     have hc:=bN n v.val a.val;simp[hs] at hc;x1 hc
   have bi:((1:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)+Complex.I • ae n v.val) *
       ae n a.val*(1 - Complex.I • ae n v.val) =
       (2*Complex.I) • (ae n v.val*ae n a.val):=by
     have br:ae n a.val*ae n v.val=-(ae n v.val*ae n a.val):=by
       rw[bc,neg_neg]
     have bs:ae n v.val*ae n a.val*ae n v.val=-ae n a.val:=by
       rw[Matrix.mul_assoc,br,Matrix.mul_neg,← Matrix.mul_assoc,b8,qy]
     calc ((1:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)+Complex.I • ae n v.val) *
           ae n a.val*(1 - Complex.I • ae n v.val)
         = (ae n a.val+Complex.I • (ae n v.val*ae n a.val))*(1 - Complex.I • ae n v.val):=by
           rw[add_mul,sv,ql]
       _ = ae n a.val+Complex.I • (ae n v.val*ae n a.val) -
           (Complex.I • (ae n a.val*ae n v.val)+(Complex.I*Complex.I) • (ae n v.val*ae n a.val*ae n v.val)):=by
           rw[mul_sub,su,add_mul,qo,ql,qo,smul_smul]
       _ = (2*Complex.I) • (ae n v.val*ae n a.val):=by
           rw[br,bs,Complex.I_mul_I];ext i j;simp;ring
   rw[ql,qo,ql,smul_smul,bm,bi,smul_smul,
       b3,smul_smul,qI v.val a.val]
   congr 1;have h1:(1 / 2:ℂ)*(2*Complex.I)*b6 (ah n v.val a.val) =
       b6 (1+ah n v.val a.val):=by
     rw[e7,pZ];ring
   rw[h1];have bx:(ae n v.val*ae n a.val)ᴴ=-(ae n v.val*ae n a.val):=by
     rw[qG,(bO n v.val).eq,(bO n a.val).eq];have:=sm Neg.neg bc;simpa using this.symm
   rw[b3,qP,(bO n (v.val ^^^ a.val)).eq] at bx;have az:=sm (fun M=>(M*ae n (v.val ^^^ a.val)).trace) bx;s1[ql,rl,rx,Matrix.trace_smul,smul_eq_mul,
     b8,qR,Fintype.card_fin,rh,qS] at az
   have bz:(2 ^ n:ℂ) ≠ 0:=by p1
   have ab:star (b6 (ah n v.val a.val))=-b6 (ah n v.val a.val) :=
     mul_right_cancel₀ bz (by simpa [neg_mul] using az)
   unfold b6 at ab ⊢;have hm:=qp (ah n v.val a.val) (by d1:0 < 4);interval_cases hmod:(ah n v.val a.val % 4)
   . exfalso;simp at ab;norm_num at ab
   . have:(1+ah n v.val a.val) % 4=2:=by o1
     simp[this]
   . exfalso;simp at ab;norm_num at ab
   . have:(1+ah n v.val a.val) % 4=0:=by o1
     simp[this]
 . have b0:ad n v.val a.val=false:=Bool.eq_false_iff.mpr hs
   s1[aM,b0,qm,↓reduceIte,sD];have bk:ae n v.val*ae n a.val=ae n a.val*ae n v.val:=by
     have hc:=bN n v.val a.val;simp[b0] at hc;x1 hc
   have a0:bB n v*ae n a.val=ae n a.val*bB n v:=by
     unfold bB;rw[ql,qo,add_mul,mul_add,sv,su,
         ql,qo,bk]
   rw[a0,Matrix.mul_assoc,ak,qT]
lemma lF (n:Nat):bV (1:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) 1:=by
 e1 ⟨by simp,by simp,fun a=>by simp⟩
lemma lG {n:Nat} {U V:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {σ τ:b9 n}
   (hU:bV U σ) (hV:bV V τ) :
   bV (U*V) (σ*τ):=by
 rcases hU with ⟨hU1,hU2,hUc⟩;rcases hV with ⟨hV1,hV2,hVc⟩;e1 ⟨?_,?_,fun a=>?_⟩
 . rw[qG,Matrix.mul_assoc,← Matrix.mul_assoc V,hV1,qy,hU1]
 . rw[qG,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hU2,qy,hV2]
 . have ab:(σ*τ).val (a,false)=σ.val (τ.val (a,false)):=rfl
   s1[ab];rw[qG,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc V,
       ← Matrix.mul_assoc (V*ae n a.val),hVc a,ql,qo]
   generalize hp:τ.val (a,false)=p
   rcases p with ⟨a1,b1⟩;cases b1
   . s1[qm,↓reduceIte,sD]
     rw[← Matrix.mul_assoc U,hUc a1]
   . have ak:(a1,false)=cf (a1,true):=rfl
     s1[↓reduceIte];rw[← Matrix.mul_assoc U,hUc a1];s1[ak,σ.2.2 (a1,true)];generalize hq:σ.val (a1,true)=q;rcases q with ⟨a2,b2⟩;cases b2 <;> simp[cf]
lemma lH {n:Nat} {U:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {σ:b9 n}
   (hU:bV U σ) :
   bV Uᴴ σ⁻¹:=by
 rcases hU with ⟨hU1,hU2,hUc⟩;e1 ⟨by simpa using hU2,by simpa using hU1,fun a=>?_⟩;set p:=σ.val⁻¹ (a,false);have ak:σ.val p=(a,false):=qC _ _;have h1:U*ae n p.1.val*Uᴴ=(if p.2 then (-1:ℂ) else 1) • ae n a.val:=by
   cases hp:p.2
   . have hp':(p.1,false)=p:=Prod.ext rfl hp.symm
     have:=hUc p.1
     rw[hp',ak] at this;simpa using this
   . have hp':(p.1,false)=cf p:=by simp[cf,hp]
     have:=hUc p.1
     rw[hp',σ.2.2 p,ak] at this;simpa [cf] using this
 have h2:=sm (fun X=>Uᴴ*X*U) h1;s1[qo,ql] at h2;rw[← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,hU2,qy,
     Matrix.mul_assoc,hU2,qT] at h2
 have h3:=sm (fun X=>(if p.2 then (-1:ℂ) else 1) • X) h2
 s1[smul_smul] at h3;have ax:(if p.2 then (-1:ℂ) else 1)*(if p.2 then (-1:ℂ) else 1)=1:=by
   cases p.2 <;> simp
 rw[ax,sD] at h3;simpa [p] using h3.symm
lemma lN {n:Nat} (γ:eI n) :
   ∃ U:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,bV U γ.val:=by
 e1 Subgroup.closure_induction (k:=Set.range (e5 n) ∪ Set.range (ba n))
   (p:=fun x _=>∃ U,bV U x) ?_ ?_ ?_ ?_ γ.2
 . rintro x (⟨v,rfl⟩ | ⟨v,rfl⟩)
   . x1 ⟨ae n v.val,lt n v⟩
   . x1 ⟨bB n v,ce n v⟩
 . x1 ⟨1,lF n⟩
 . rintro x y _ _ ⟨U,hU⟩ ⟨V,hV⟩
   x1 ⟨U*V,lG hU hV⟩
 . rintro x _ ⟨U,hU⟩
   x1 ⟨Uᴴ,lH hU⟩
lemma gw {n:Nat} {U:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {σ:b9 n}
   (hU:bV U σ) {S:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
   (hS:S ∈ bC n) :
   U*S*Uᴴ ∈ bC n:=by
 rcases hU with ⟨hU1,hU2,hUc⟩;rcases hS with ⟨g,⟨hcomm,hind,hneg⟩,rfl⟩;let g':Fin n->SignedPauliN n:=fun i =>
   let p:=σ.val ((g i).2,false);(xor (g i).1 p.2,p.1)
 have ab:∀ i:Fin n,(g' i).toMatrix=U*(g i).toMatrix*Uᴴ:=by
   intro i;have hc:=hUc (g i).2;cases hgi:(g i).1 <;> cases hp:(σ.val ((g i).2,false)).2 <;>
     simp[g',SignedPauliN.toMatrix,hgi,hp,hc]
 have hprod':∀ a:Fin n->Bool,aV g' a=U*aV g a*Uᴴ:=by
   intro a;unfold aV;have ax:∀ l:List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
       (l.map fun M=>U*M*Uᴴ).prod=U*l.prod*Uᴴ:=by
     intro l;induction l with
     | nil=>simp[hU1]
     | cons M Ms ih =>
       s1[qV,q6,ih]
       calc U*M*Uᴴ*(U*Ms.prod*Uᴴ)
           = U*M*((Uᴴ*U)*Ms.prod)*Uᴴ:=by s1[Matrix.mul_assoc]
         _ = U*(M*Ms.prod)*Uᴴ:=by rw[hU2,qy];s1[Matrix.mul_assoc]
   have az:(List.ofFn fun i=>if a i then (g' i).toMatrix else 1) =
       (List.ofFn fun i=>if a i then (g i).toMatrix else 1).map (fun M=>U*M*Uᴴ):=by
     rw[rZ];a1 rm <;> s1[r0,rS,rk];intro i _ _;cases a ⟨i,by o1⟩
     . simp[hU1]
     . simp[ab]
   rw[az,ax]
 have hg':fy n g':=by
   e1 ⟨fun i j=>?_,fun a ha=>?_,fun a ha=>?_⟩
   . rw[ab,ab]
     calc U*(g i).toMatrix*Uᴴ*(U*(g j).toMatrix*Uᴴ)
         = U*(g i).toMatrix*((Uᴴ*U)*(g j).toMatrix)*Uᴴ:=by s1[Matrix.mul_assoc]
       _ = U*((g i).toMatrix*(g j).toMatrix)*Uᴴ:=by rw[hU2,qy];s1[Matrix.mul_assoc]
       _ = U*((g j).toMatrix*(g i).toMatrix)*Uᴴ:=by rw[hcomm i j]
       _ = U*(g j).toMatrix*((Uᴴ*U)*(g i).toMatrix)*Uᴴ:=by rw[hU2,qy];s1[Matrix.mul_assoc]
       _ = U*(g j).toMatrix*Uᴴ*(U*(g i).toMatrix*Uᴴ):=by s1[Matrix.mul_assoc]
   . rw[hprod'] at ha
     have:=sm (fun X=>Uᴴ*X*U) ha
     s1[qT,← Matrix.mul_assoc Uᴴ,qy,
                Matrix.mul_assoc,hU2,qT] at this
     x1 hind a this
   . rw[hprod'] at ha
     have:=sm (fun X=>Uᴴ*X*U) ha
     s1[Matrix.mul_neg,rl,qT,← Matrix.mul_assoc Uᴴ,
                qy,Matrix.mul_assoc,hU2,qT] at this
     x1 hneg a this
 e1 ⟨g',hg',?_⟩
 unfold aT;rw[qo,ql,qu,qz];congr 1;a1 qj rfl;intro a _;x1 (hprod' a).symm
def bM (n:Nat) (y:Fin (4 ^ n)->ℝ):Prop :=
 y ⟨0,by p1⟩=0 /\
 ∀ S ∈ bC n,∑ a:Fin (4 ^ n),y a*aE n S a<=1
lemma jO {n:Nat} {U:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {σ:b9 n}
   (hU:bV U σ) (y:Fin (4 ^ n)->ℝ) (S:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
   ∑ a:Fin (4 ^ n),as σ y a*aE n S a =
   ∑ a:Fin (4 ^ n),y a*aE n (U*S*Uᴴ) a:=by
 rcases hU with ⟨hU1,hU2,hUc⟩;let π:Fin (4 ^ n) ≃ Fin (4 ^ n) :=
   { toFun:=fun a=>(σ.val (a,false)).1
     invFun:=fun b=>(σ.val⁻¹ (b,false)).1
     left_inv:=fun a=>by
       dsimp;rcases hσ:σ.val (a,false) with ⟨a1,b1⟩;cases b1
       . change (σ.val.symm (a1,false)).1=a
         rw[← hσ,rI]
       . change (σ.val.symm (a1,false)).1=a
         have ab:(a1,false)=cf (a1,true):=rfl;have ak:=((b9 n).inv_mem σ.2).2 (a1,true);rw[ab];change (σ.val⁻¹ (cf (a1,true))).1=a;rw[ak];change (cf (σ.val.symm (a1,true))).1=a;rw[← hσ,rI];rfl
     right_inv:=fun b=>by
       dsimp;rcases hσ:σ.val⁻¹ (b,false) with ⟨b1,c1⟩;cases c1
       . change (σ.val (b1,false)).1=b
         rw[← hσ];x1 sm Prod.fst (qC σ.val (b,false))
       . change (σ.val (b1,false)).1=b
         have ab:(b1,false)=cf (b1,true):=rfl;rw[ab,σ.2.2 (b1,true),← hσ];change (cf (σ.val (σ.val.symm (b,false)))).1=b;rw[qC];rfl }
 e1 Fintype.sum_equiv π _ _ fun a=>?_
 s1[as,π,Equiv.coe_fn_mk,aE];have a0:((U*S*Uᴴ)*ae n (σ.val (a,false)).1.val).trace =
     (if (σ.val (a,false)).2 then (-1:ℂ) else 1)*(S*ae n a.val).trace:=by
   have ax:=hUc a;have az:Uᴴ*ae n (σ.val (a,false)).1.val*U =
       (if (σ.val (a,false)).2 then (-1:ℂ) else 1) • ae n a.val:=by
     have h1:=sm (fun X=>Uᴴ*X*U) ax;s1[qo,ql] at h1;rw[← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,hU2,qy,
         Matrix.mul_assoc,hU2,qT] at h1
     have h2:=sm (fun X=>(if (σ.val (a,false)).2 then (-1:ℂ) else 1) • X) h1
     s1[smul_smul] at h2;have a2:(if (σ.val (a,false)).2 then (-1:ℂ) else 1) *
                (if (σ.val (a,false)).2 then (-1:ℂ) else 1)=1:=by
       cases (σ.val (a,false)).2 <;> simp
     rw[a2,sD] at h2;x1 h2.symm
   calc ((U*S*Uᴴ)*ae n (σ.val (a,false)).1.val).trace
       = (S*(Uᴴ*ae n (σ.val (a,false)).1.val*U)).trace:=by
         rw[Matrix.mul_assoc U S,Matrix.mul_assoc U,r9 U];s1[Matrix.mul_assoc]
     _ = (if (σ.val (a,false)).2 then (-1:ℂ) else 1)*(S*ae n a.val).trace:=by
         rw[az,qo,Matrix.trace_smul,smul_eq_mul]
 rw[a0];cases (σ.val (a,false)).2 <;> simp
lemma lM {n:Nat} {y:Fin (4 ^ n)->ℝ} (hy:bM n y) (γ:eI n) :
   bM n (as γ.val y):=by
 rcases lN γ with ⟨U,hU⟩;e1 ⟨?_,fun S hS=>?_⟩
 . unfold as
   have h0:=γ.val.2.1 false;change (if (γ.val.val (⟨0,by p1⟩,false)).2 then _ else _)=0
   rw[h0];x1 hy.1
 . rw[jO hU y S]
   x1 hy.2 (U*S*Uᴴ) (gw hU hS)
end CliffordGroup
section HahnBanach
lemma jq {α:Type*} [Fintype α] [DecidableEq α] :
   ∀ (l:List (α->ℂ)),
     (l.map Matrix.diagonal).prod=Matrix.diagonal (fun i=>(l.map fun d=>d i).prod)
 | []=>by ext i j;by_cases h:i=j <;> simp[h]
 | d :: ds=>by
   s1[qV,q6,jq ds,rO]
lemma gt (n:Nat) (x:Fin (2 ^ n)) :
   (Matrix.of fun i j:Fin (2 ^ n)=>if i=x/\j=x then (1:ℂ) else 0) ∈
     bC n:=by
 let zIdx (k:Fin n):Fin (4 ^ n) :=
   ⟨2 ^ (n+k.val),by
     have h4:(4:Nat) ^ n=2 ^ (2*n):=by rw[pow_mul];norm_num
     rw[h4];x1 ru (by d1) (by o1)⟩
 let g:Fin n->SignedPauliN n:=fun k=>(bJ x.val k.val == 1,zIdx k);have bm:∀ (k m:Fin n),ai n (zIdx k).val m.val=if m=k then 2 else 0:=by
   intro k m;a1 Fin.ext;s1[ai,zIdx];have h1:(2 ^ (n+k.val) / 2 ^ m.val) % 2=0:=by
     have az:2 ^ (n+k.val)=2 ^ m.val*(2*2 ^ (n+k.val - m.val - 1)):=by
       have:m.val+1+(n+k.val - m.val - 1)=n+k.val:=by o1
       calc 2 ^ (n+k.val)=2 ^ (m.val+1+(n+k.val - m.val - 1)):=by rw[this]
         _ = 2 ^ m.val*(2*2 ^ (n+k.val - m.val - 1)):=by ring
     rw[az,Nat.mul_div_cancel_left _ (by p1)];omega
   rw[h1,st];by_cases hmk:m=k
   . subst hmk;simp[Nat.div_self (by p1:0 < 2 ^ (n+m.val))]
   . rw[sl hmk]
     have br:m.val ≠ k.val:=fun h=>hmk (Fin.ext h);by_cases hlt:k.val < m.val
     . rw[qq (ru (by d1) (by o1))];rfl
     . have az:2 ^ (n+k.val)=2 ^ (n+m.val)*(2*2 ^ (k.val - m.val - 1)):=by
         have:(n+m.val)+1+(k.val - m.val - 1)=n+k.val:=by o1
         calc 2 ^ (n+k.val)=2 ^ ((n+m.val)+1+(k.val - m.val - 1)):=by rw[this]
           _ = 2 ^ (n+m.val)*(2*2 ^ (k.val - m.val - 1)):=by ring
       rw[az,Nat.mul_div_cancel_left _ (by p1)];omega
 have ax:∀ k:Fin n,
     (g k).toMatrix=Matrix.diagonal (fun i:Fin (2 ^ n) =>
       if bJ i.val k.val=bJ x.val k.val then (1:ℂ) else -1):=by
   intro k;have a0:∀ (i j:Fin (2 ^ n)),
       ae n (zIdx k).val i j =
         if i=j then (if bJ i.val k.val=0 then (1:ℂ) else -1) else 0:=by
     intro i j;s1[ae,Matrix.of_apply];by_cases hij:i=j
     . subst hij;rw[sk rfl]
       have ab:∀ m:Fin n,aQ (ai n (zIdx k).val m.val) (bJ i.val m.val) (bJ i.val m.val) =
           if m=k then (if bJ i.val k.val=0 then 1 else -1) else 1:=by
         intro m;rw[bm k m];by_cases hmk:m=k
         . subst hmk;s1[if_true]
           have h2:∀ b:Fin 2,aQ 2 b b=if b=0 then 1 else -1:=by
             intro b;fin_cases b <;> simp[aQ]
           x1 h2 (bJ i.val m.val)
         . s1[hmk,if_false,cx,se]
       simp_rw [ab];simp
     . rw[sl hij]
       have bs:∃ m:Fin n,bJ i.val m.val ≠ bJ j.val m.val:=by
         by_contra hall;push Not at hall;x1 hij ((iu).mp hall)
       rcases bs with ⟨m,hm⟩;e1 rA (qk m) ?_;rw[bm k m];by_cases hmk:m=k
       . rw[sk hmk]
         have h2:∀ a b:Fin 2,a ≠ b->aQ 2 a b=0:=by
           intro a b hab;fin_cases a <;> fin_cases b <;> simp_all [aQ]
         x1 h2 _ _ hm
       . rw[sl hmk,cx,Matrix.one_apply_ne hm]
   ext i j;s1[SignedPauliN.toMatrix,g,Matrix.diagonal_apply];by_cases hij:i=j
   . subst hij
     have b2:∀ bi bx:Fin 2,
         (if (bx == 1)=true then -(if bi=0 then (1:ℂ) else -1) else if bi=0 then 1 else -1) =
         if bi=bx then 1 else -1:=by
       intro bi bx;fin_cases bi <;> fin_cases bx <;> simp
     cases hb:(bJ x.val k.val == 1) <;>
       simp[a0 i i] <;> simpa [hb] using b2 (bJ i.val k.val) (bJ x.val k.val)
   . cases (bJ x.val k.val == 1) <;> simp[a0 i j,hij]
 have ak:∀ a:Fin n->Bool,
     aV g a=Matrix.diagonal (fun i:Fin (2 ^ n) =>
       ∏ k:Fin n,if a k && (bJ i.val k.val != bJ x.val k.val) then (-1:ℂ) else 1):=by
   intro a;unfold aV;have ca:(List.ofFn fun k:Fin n=>if a k then (g k).toMatrix else 1) =
       (List.ofFn fun k:Fin n=>fun i:Fin (2 ^ n) =>
         if a k && (bJ i.val k.val != bJ x.val k.val) then (-1:ℂ) else 1).map Matrix.diagonal:=by
     rw[rZ];a1 rm <;> s1[r0,rS,rk];intro k _ _;ext i j;cases ha:a ⟨k,by o1⟩
     . simp[Matrix.one_apply,Matrix.diagonal_apply]
     . s1[if_true,Bool.true_and,ax,Matrix.diagonal_apply]
       by_cases hij:i=j
       . subst hij
         by_cases hbit:bJ i.val k=bJ x.val k <;> simp[hbit]
       . simp[hij]
   rw[ca,jq];congr 1;funext i;rw[rZ];x1 List.prod_ofFn
 have hg:fy n g:=by
   e1 ⟨fun i j=>?_,fun a ha=>?_,fun a ha=>?_⟩
   . rw[ax i,ax j,rO,rO]
     congr 1;funext z;ring
   . funext k
     by_contra br
     have cs:a k=true:=by cases h:a k <;> simp_all
     let y:Fin (2 ^ n):=(gD n).symm (fun m=>if m=k then 1 - bJ x.val k.val else bJ x.val m.val)
     have bz:∀ m:Fin n,bJ y.val m.val=if m=k then 1 - bJ x.val k.val else bJ x.val m.val:=fun m =>
       congrFun ((gD n).apply_symm_apply _) m
     have a2:=congrFun (congrFun ha y) y;rw[ak a,Matrix.diagonal_apply_eq,se] at a2;have ab:∀ m:Fin n,(if a m && (bJ y.val m.val != bJ x.val m.val) then (-1:ℂ) else 1) =
         if m=k then -1 else 1:=by
       intro m;rw[bz m];by_cases hmk:m=k
       . subst hmk
         have b0:(1 - bJ x.val m.val) ≠ bJ x.val m.val:=by
           have:∀ b:Fin 2,1 - b ≠ b:=by intro b;fin_cases b <;> decide
           x1 this _
         simp[cs,b0]
       . simp[hmk]
     simp_rw [ab] at a2;simp at a2;norm_num at a2
   ·
     have bc:=congrFun (congrFun ha x) x;rw[ak a,Matrix.diagonal_apply_eq,Matrix.neg_apply,se] at bc;simp at bc;norm_num at bc
 e1 ⟨g,hg,?_⟩
 ext i j;unfold aT;s1[Matrix.of_apply,Matrix.smul_apply,ry,ak,Matrix.diagonal_apply,smul_eq_mul];by_cases hij:i=j
 . subst hij
   s1[if_true,and_self];have bk:∑ a:Fin n->Bool,∏ k:Fin n,(if a k && (bJ i.val k.val != bJ x.val k.val) then (-1:ℂ) else 1) =
       ∏ k:Fin n,∑ b:Bool,(if b && (bJ i.val k.val != bJ x.val k.val) then (-1:ℂ) else 1):=by
     symm;x1 Fintype.prod_sum (fun (k:Fin n) (b:Bool) =>
       if b && (bJ i.val k.val != bJ x.val k.val) then (-1:ℂ) else 1)
   rw[bk];by_cases hix:i=x
   . subst hix
     have ab:∀ k:Fin n,(∑ b:Bool,if b && (bJ i.val k.val != bJ i.val k.val) then (-1:ℂ) else 1)=2:=by
       intro k;simp
     simp_rw [ab];s1[↓reduceIte,rV,q3,Fintype.card_fin];have c0:(2 ^ n:ℂ) ≠ 0:=by p1
     field_simp [c0]
   . rw[sl hix]
     have bs:∃ k:Fin n,bJ i.val k.val ≠ bJ x.val k.val:=by
       by_contra hall;push Not at hall;x1 hix ((iu).mp hall)
     rcases bs with ⟨k,hk⟩;have b1:(∑ b:Bool,if b && (bJ i.val k.val != bJ x.val k.val) then (-1:ℂ) else 1)=0:=by
       have br:(bJ i.val k.val != bJ x.val k.val)=true:=bne_iff_ne.mpr hk;simp[br]
     rw[rA (qk k) b1,so]
 . have cp:¬(i=x/\j=x):=fun ⟨h1,h2⟩=>hij (h1.trans h2.symm)
   simp[hij,cp]
lemma iA (n:Nat) :
   (1 / (2 ^ n:ℂ)) • (1:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈
     convexHull ℝ (bC n):=by
 let E (x:Fin (2 ^ n)):Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
   Matrix.of fun i j=>if i=x/\j=x then (1:ℂ) else 0
 have ax:∀ x:Fin (2 ^ n),E x ∈ bC n:=gt n;have az:(1 / (2 ^ n:ℂ)) • (1:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
     ∑ x:Fin (2 ^ n),(1 / (2 ^ n:ℝ)) • E x:=by
   ext i j;s1[Matrix.smul_apply,ry,Matrix.one_apply,E,Matrix.of_apply,
     Complex.real_smul,smul_eq_mul]
   by_cases hij:i=j
   . subst hij
     s1[if_true,and_self,mul_ite,su,so,Finset.sum_ite_eq,qk];push_cast;ring
   . s1[hij,if_false,so]
     symm;a1 qE;intro x _;have:¬(i=x/\j=x):=fun ⟨h1,h2⟩=>hij (h1.trans h2.symm);simp[this]
 rw[az];have ak:∑ _x:Fin (2 ^ n),(1 / (2 ^ n:ℝ))=1:=by simp
 have a0:=(Finset.univ:Finset (Fin (2 ^ n))).centerMass_mem_convexHull
   (w:=fun _:Fin (2 ^ n)=>(1 / (2 ^ n:ℝ))) (z:=E)
   (fun _ _=>by p1)
   (by rw[ak];norm_num)
   (fun x _=>ax x)
 have ab:Finset.univ.centerMass (fun _:Fin (2 ^ n)=>(1 / (2 ^ n:ℝ))) E =
     ∑ x:Fin (2 ^ n),(1 / (2 ^ n:ℝ)) • E x:=by
   unfold Finset.centerMass;rw[ak,inv_one,sD]
 rwa [ab] at a0
theorem dual_bound_implies_main
   (b2:∀ y:Fin 64->ℝ,bM 3 y->∑ a:Fin 64,(y a) ^ 2<=15) :
   ∀ (ρ:Matrix (Fin 8) (Fin 8) ℂ),
     IsDensityMatrix ρ->((ρ ^ 2).trace).re<=(2:ℝ) / 15->ρ ∈ stabPolytope:=by
 intro ρ ⟨hH,_,hTr⟩ hpurity;let φ:Matrix (Fin 8) (Fin 8) ℂ →ₗ[ℝ] (Fin 64->ℝ) :=
   { toFun:=fun M a=>aE 3 M a
     map_add':=fun M N=>by funext a;simp[aE,Matrix.add_mul,Matrix.trace_add]
     map_smul':=fun r M=>by
       funext a;simp[aE,Complex.real_smul,Matrix.trace_smul] }
 let K:Set (Fin 64->ℝ):=convexHull ℝ (φ '' stabilizerProjectors)
 suffices hφρ:φ ρ ∈ K by
   have ax:K=φ '' stabPolytope:=by
     unfold K stabPolytope;x1 (LinearMap.image_convexHull φ stabilizerProjectors).symm
   rw[ax] at hφρ;rcases hφρ with ⟨σ,hσ_mem,hφeq⟩;have hσ_herm:σ.IsHermitian:=by
     have ca:stabilizerProjectors ⊆ {M:Matrix (Fin 8) (Fin 8) ℂ | M.IsHermitian}:=by
       rw[← ch];rintro S ⟨g,hg,rfl⟩;x1 (d0 hg).1
     have b0:Convex ℝ {M:Matrix (Fin 8) (Fin 8) ℂ | M.IsHermitian}:=by
       intro A hA B hB a b _ _ _;change (a • A+b • B).IsHermitian;rw[Matrix.IsHermitian,Matrix.conjTranspose_add];have da:∀ (r:ℝ) (M:Matrix (Fin 8) (Fin 8) ℂ),M.IsHermitian->(r • M)ᴴ=r • M:=by
         intro r M hM;ext i j;s1[Matrix.conjTranspose_apply,Matrix.smul_apply,Complex.real_smul,star_mul',
           Complex.star_def,Complex.conj_ofReal]
         have:=congrFun (congrFun hM.eq i) j
         simpa [Matrix.conjTranspose_apply] using sm ((r:ℂ) * ·) this
       rw[da a A hA,da b B hB]
     x1 (convexHull_min ca b0) hσ_mem
   have hρeq:ρ=σ:=by
     rw[gj (n:=3) hH,gj (n:=3) hσ_herm];congr 1;a1 qj rfl;intro a _;have:=congrFun hφeq a;congr 1;simpa [φ] using this.symm
   rw[hρeq];x1 hσ_mem
 by_contra hnot
 have bi:Convex ℝ K:=convex_convexHull ℝ _
 have ak:IsClosed K :=
   ((stabilizerProjectors_finite.image φ).isCompact_convexHull ℝ).isClosed
 rcases geometric_hahn_banach_point_closed bi ak hnot with ⟨f,u,hfu,hlt⟩;have bm:φ ((1 / (8:ℂ)) • (1:Matrix (Fin 8) (Fin 8) ℂ)) ∈ K:=by
   have db:=iA 3;rw[ch] at db;have ax:K=φ '' stabPolytope:=(LinearMap.image_convexHull φ stabilizerProjectors).symm
   rw[ax];e1 ⟨(1 / (8:ℂ)) • (1:Matrix (Fin 8) (Fin 8) ℂ),?_,rfl⟩;unfold stabPolytope;have h8:(1 / (2 ^ 3:ℂ))=(1 / (8:ℂ)):=by n1
   rwa [← h8]
 have br:∀ v:Fin 64->ℝ,f v=∑ a:Fin 64,v a*f (Pi.single a 1):=by
   intro v;have hv:v=∑ a:Fin 64,v a • Pi.single a (1:ℝ):=by
     ext b;simp[Finset.sum_apply,Pi.single_apply]
   conv_lhs=>rw[hv]
   rw[map_sum];a1 qj rfl;intro a _;rw[map_smul,smul_eq_mul]
 have hφ_mm:φ ((1 / (8:ℂ)) • (1:Matrix (Fin 8) (Fin 8) ℂ))=Pi.single ⟨0,by d1⟩ 1:=by
   funext a;s1[φ,LinearMap.coe_mk,AddHom.coe_mk,aE,ql,qy,
     Matrix.trace_smul,smul_eq_mul,eQ]
   by_cases ha:a=⟨0,by d1⟩
   . subst ha;simp;norm_num
   . have bs:a.val ≠ 0:=fun h=>ha (Fin.ext h)
     have bs':a ≠ 0:=ha;simp[bs,bs']
 have b1:u < f (Pi.single ⟨0,by d1⟩ 1):=by
   rw[← hφ_mm];x1 hlt _ bm
 set α:ℝ:=f (Pi.single ⟨0,by d1⟩ 1) - u
 have hα_pos:0 < α:=by linarith
 let y:Fin 64->ℝ:=fun a=>if a.val=0 then 0 else -(1 / α)*f (Pi.single a 1)
 have bx:∀ M:Matrix (Fin 8) (Fin 8) ℂ,M.trace=1 ->
     ∑ a:Fin 64,y a*aE 3 M a=(1 / α)*(f (Pi.single ⟨0,by d1⟩ 1) - f (φ M)):=by
   intro M c2;have h0:aE 3 M ⟨0,by d1⟩=1:=by rw[gk,c2];simp
   have cs:∑ a:Fin 64,y a*aE 3 M a =
       ∑ a ∈ Finset.univ.erase (⟨0,by d1⟩:Fin 64),(-(1 / α)*f (Pi.single a 1))*aE 3 M a:=by
     rw[← qs _ _ (qk (⟨0,by d1⟩:Fin 64))];s1[y,↓reduceIte,sp,st];a1 qj rfl;intro a ha;have bs:a.val ≠ 0:=fun h=>(Finset.mem_erase.mp ha).1 (Fin.ext h);simp[bs]
   rw[cs];have dp:f (φ M)=f (Pi.single ⟨0,by d1⟩ 1) +
       ∑ a ∈ Finset.univ.erase (⟨0,by d1⟩:Fin 64),aE 3 M a*f (Pi.single a 1):=by
     rw[br (φ M),← qs _ _ (qk (⟨0,by d1⟩:Fin 64))];have:φ M ⟨0,by d1⟩=1:=h0;rw[this,sv];rfl
   rw[dp];have:f (Pi.single ⟨0,by d1⟩ 1) - (f (Pi.single ⟨0,by d1⟩ 1) +
       ∑ a ∈ Finset.univ.erase (⟨0,by d1⟩:Fin 64),aE 3 M a*f (Pi.single a 1)) =
       -(∑ a ∈ Finset.univ.erase (⟨0,by d1⟩:Fin 64),aE 3 M a*f (Pi.single a 1)):=by ring
   rw[this,mul_neg,qu,← rE];a1 qj rfl;intro a _;ring
 have bk:bM 3 y:=by
   e1 ⟨by simp[y],fun S hS=>?_⟩
   have c0:S.trace=1:=by
     rcases hS with ⟨g,hg,rfl⟩;x1 (d0 hg).2.2.1
   change ∑ a:Fin 64,y a*aE 3 S a<=1;rw[bx S c0];have ds:φ S ∈ K:=subset_convexHull ℝ _ ⟨S,by rwa [← ch],rfl⟩
   have c1:u < f (φ S):=hlt _ ds;have du:f (Pi.single ⟨0,by d1⟩ 1) - f (φ S)<=α:=by linarith
   have h1:(1 / α)*(f (Pi.single ⟨0,by d1⟩ 1) - f (φ S))<=(1 / α)*α :=
     sC du (by p1)
   have hα_ne:α ≠ 0:=sy hα_pos;rw[one_div_mul_cancel hα_ne] at h1;x1 h1
 have bz:1 < ∑ a:Fin 64,y a*aE 3 ρ a:=by
   rw[bx ρ hTr];have dv:α < f (Pi.single ⟨0,by d1⟩ 1) - f (φ ρ):=by linarith
   have h1:(1 / α)*α < (1 / α)*(f (Pi.single ⟨0,by d1⟩ 1) - f (φ ρ)) :=
     mul_lt_mul_of_pos_left dv (by p1)
   have hα_ne:α ≠ 0:=sy hα_pos;rw[one_div_mul_cancel hα_ne] at h1;x1 h1
 have az:∑ a:Fin 64,(y a) ^ 2<=15:=b2 y bk;have a0:∑ a ∈ Finset.univ.erase (⟨0,by d1⟩:Fin 64),(aE 3 ρ a) ^ 2<=1 / 15:=by
   have hp:=lq (n:=3) hH hTr;have ab:∑ a ∈ Finset.univ.erase (⟨0,by d1⟩:Fin 64),(aE 3 ρ a) ^ 2 =
       ∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ 3)),(aE 3 ρ a) ^ 2:=rfl
   rw[show (1 / (2 ^ 3:ℝ))=1 / 8 by n1] at hp
   rw[ab];linarith
 have fl:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase (⟨0,by d1⟩:Fin 64)) y (aE 3 ρ);have ab:∑ a:Fin 64,y a*aE 3 ρ a =
     ∑ a ∈ Finset.univ.erase (⟨0,by d1⟩:Fin 64),y a*aE 3 ρ a:=by
   rw[← qs _ _ (qk (⟨0,by d1⟩:Fin 64))];simp[y]
 have a2:∑ a ∈ Finset.univ.erase (⟨0,by d1⟩:Fin 64),(y a) ^ 2<=15:=by
   calc ∑ a ∈ Finset.univ.erase (⟨0,by d1⟩:Fin 64),(y a) ^ 2
       <= ∑ a:Fin 64,(y a) ^ 2:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..) (fun _ _ _=>sq_nonneg _)
     _<=15:=az
 have bc:(∑ a ∈ Finset.univ.erase (⟨0,by d1⟩:Fin 64),y a*aE 3 ρ a) ^ 2<=1:=by
   calc (∑ a ∈ Finset.univ.erase (⟨0,by d1⟩:Fin 64),y a*aE 3 ρ a) ^ 2
       <= (∑ a ∈ Finset.univ.erase (⟨0,by d1⟩:Fin 64),(y a) ^ 2) *
         (∑ a ∈ Finset.univ.erase (⟨0,by d1⟩:Fin 64),(aE 3 ρ a) ^ 2):=fl
     _<=15*(1 / 15):=mul_le_mul a2 a0
         (ri fun _ _=>sq_nonneg _) (by n1)
     _ = 1:=by n1
 rw[ab] at bz;nlinarith
end HahnBanach
section RecursiveConstraints
def aU (m q:Nat):Nat :=
 (q % 2 ^ m)*2+(q / 2 ^ m)*2 ^ (m+2)
lemma dQ {m q:Nat} (hq:q < 4 ^ m):aU m q < 4 ^ (m+1):=by
 unfold aU;have a2:4 ^ m=2 ^ m*2 ^ m:=by rw[← mul_pow];norm_num
 have az:4 ^ (m+1)=4*4 ^ m:=by ring
 have ab:q / 2 ^ m < 2 ^ m:=by
  rw[q1 (by p1)];omega
 have ak:q % 2 ^ m < 2 ^ m:=qp _ (by p1);have ax:2 ^ (m+2)=4*2 ^ m:=by ring
 rw[ax];have h1:(q / 2 ^ m)*(4*2 ^ m)<=(2 ^ m - 1)*(4*2 ^ m) :=
  q5 _ (rN ab)
 have h2:(2 ^ m - 1)*(4*2 ^ m)+4*2 ^ m=4*(2 ^ m*2 ^ m):=by
  have a0:1<=2 ^ m:=rB;zify [a0];ring
 omega
lemma cG (m q:Nat):ai (m+1) (aU m q) 0=0:=by
 a1 Fin.ext
 s1[ai,aU,sz,rg,sr,Fin.val_zero];have h1:((q % 2 ^ m)*2+(q / 2 ^ m)*2 ^ (m+2)) % 2=0:=by
  have h2:(q % 2 ^ m)*2+(q / 2 ^ m)*2 ^ (m+2)=2*((q % 2 ^ m)+(q / 2 ^ m)*2 ^ (m+1)):=by
   have:2 ^ (m+2)=2*2 ^ (m+1):=by ring
   rw[this];ring
  rw[h2];x1 rf 2 _
 have h2:(((q % 2 ^ m)*2+(q / 2 ^ m)*2 ^ (m+2)) / 2 ^ (m+1)) % 2=0:=by
  have ak:(q % 2 ^ m)*2 < 2 ^ (m+1):=by
   have:=qp q (by p1:0 < 2 ^ m)
   have:2 ^ (m+1)=2 ^ m*2:=by ring
   omega
  have ab:2 ^ (m+2)=2 ^ (m+1)*2:=by ring
  rw[ab,← rM,ro (q / 2 ^ m) (2 ^ (m+1)),rM,
    ro (2 ^ (m+1)),qF _ _ (by p1),qq ak]
  omega
 omega
lemma cH (m q k:Nat) (hk:k < m) :
   ai (m+1) (aU m q) (k+1)=ai m q k:=by
 a1 Fin.ext
 s1[ai,aU];have h1:(((q % 2 ^ m)*2+(q / 2 ^ m)*2 ^ (m+2)) / 2 ^ (k+1)) % 2=(q / 2 ^ k) % 2:=by
   have ab:2 ^ (k+1)=2 ^ k*2:=by ring
   have ak:2 ^ (m+2)=2 ^ (k+1)*(2*2 ^ (m - k)):=by
     have:(k+1)+1+(m - k)=m+2:=by o1
     calc 2 ^ (m+2)=2 ^ ((k+1)+1+(m - k)):=by rw[this]
       _ = 2 ^ (k+1)*(2*2 ^ (m - k)):=by ring
   rw[ak,← rM,ro (q / 2 ^ m),rM,ro (2 ^ (k+1)),
       qF _ _ (by p1)]
   have a2:((q / 2 ^ m)*(2*2 ^ (m - k)))=2*((q / 2 ^ m)*2 ^ (m - k)):=by ring
   rw[a2,Nat.add_mul_mod_self_left,ab,Nat.mul_div_mul_right _ _ (by d1)];have ax:2 ^ (k+1) ∣ 2 ^ m:=Nat.pow_dvd_pow 2 hk;have az:(q % 2 ^ m) % 2 ^ (k+1)=q % 2 ^ (k+1):=Nat.mod_mod_of_dvd q ax;have a0:∀ u,(u / 2 ^ k) % 2=(u % 2 ^ (k+1)) / 2 ^ k:=by
     intro u;rw[rP,Nat.mod_mul_right_div_self]
   rw[a0 (q % 2 ^ m),a0 q,az]
 have h2:(((q % 2 ^ m)*2+(q / 2 ^ m)*2 ^ (m+2)) / 2 ^ (m+1+(k+1))) % 2 =
     (q / 2 ^ (m+k)) % 2:=by
   have bc:(q % 2 ^ m)*2 < 2 ^ (m+2):=by
     have:=qp q (by p1:0 < 2 ^ m)
     have:2 ^ (m+2)=4*2 ^ m:=by ring
     omega
   have bi:m+1+(k+1)=(m+2)+k:=by o1
   rw[bi,show 2 ^ ((m+2)+k)=2 ^ (m+2)*2 ^ k by rw[Nat.pow_add],
       ← qw,
       qF _ _ (by p1),qq bc,st,
       qw,← Nat.pow_add]
 rw[h1,h2]
lemma cz (m q:Nat) :
  ai (m+1) (aU m q+1) 0=1:=by
 a1 Fin.ext
 s1[ai,aU,sz,rg,sr,rX];have h1:((q % 2 ^ m)*2+(q / 2 ^ m)*2 ^ (m+2)+1) % 2=1:=by
  have ax:(q % 2 ^ m)*2+(q / 2 ^ m)*2 ^ (m+2)+1 =
    2*((q % 2 ^ m)+(q / 2 ^ m)*2 ^ (m+1))+1:=by
   have:2 ^ (m+2)=2*2 ^ (m+1):=by ring
   rw[this];ring
  rw[ax];omega
 have h2:(((q % 2 ^ m)*2+(q / 2 ^ m)*2 ^ (m+2)+1) / 2 ^ (m+1)) % 2=0:=by
  have az:(q % 2 ^ m)*2+1 < 2 ^ (m+1):=by
   have:=qp q (by p1:0 < 2 ^ m)
   have:2 ^ (m+1)=2 ^ m*2:=by ring
   omega
  have ab:2 ^ (m+2)=2 ^ (m+1)*2:=by ring
  have ak:(q % 2 ^ m)*2+(q / 2 ^ m)*2 ^ (m+2)+1 =
    ((q % 2 ^ m)*2+1)+((q / 2 ^ m)*2)*2 ^ (m+1):=by rw[ab];ring
  rw[ak,qF _ _ (by p1),qq az];omega
 omega
lemma bP (m q:Nat):aU m q % 2=0:=by
 unfold aU;have ab:(q % 2 ^ m)*2+(q / 2 ^ m)*2 ^ (m+2) =
   2*((q % 2 ^ m)+(q / 2 ^ m)*2 ^ (m+1)):=by
  have:2 ^ (m+2)=2*2 ^ (m+1):=by ring
  rw[this];ring
 rw[ab];x1 rf 2 _
lemma dc (m q k:Nat) (hk:k < m) :
   ai (m+1) (aU m q+1) (k+1)=ai m q k:=by
 have a0:aU m q+1=aU m q ^^^ 1:=by
   have a2:=bP m q;have ab:∀ u,u % 2=0->u ^^^ 1=u+1:=by
     intro u hu;a1 qA;intro i;cases i with
     | zero=>simp[Nat.testBit_zero]
     | succ i =>
       rw[qQ];have h1:Nat.testBit 1 (i+1)=false:=by
         rw[Nat.testBit_eq_decide_div_mod_eq];have:1 < 2 ^ (i+1):=qv (by o1);rw[qq this];decide
       have h2:(u+1) / 2 ^ (i+1)=u / 2 ^ (i+1):=by
         have ak:2 ^ (i+1)=2*2 ^ i:=by ring
         rw[ak,← qw,← qw];congr 1;omega
       simp[h1,Nat.testBit_eq_decide_div_mod_eq,h2]
   x1 (ab _ a2).symm
 rw[a0,← cH m q k hk];a1 Fin.ext;rw[fQ];have bc:ai (m+1) 1 (k+1)=0:=by
   a1 Fin.ext
   s1[ai,Fin.val_zero];have ax:1 < 2 ^ (k+1):=qv (by o1);have az:1 < 2 ^ (m+1+(k+1)):=qv (by o1);rw[qq ax,qq az]
 rw[bc];simp
def aO (m:Nat):Fin (2 ^ (m+1)) ≃ Fin 2 × Fin (2 ^ m) where
 toFun x:=(bJ x.val 0,⟨x.val / 2,by
   rw[q1 (by d1)];have hx:x.val < 2 ^ (m+1):=x.isLt;have hp:2 ^ (m+1)=2 ^ m*2:=by ring
   omega⟩)
 invFun p:=⟨p.1.val+2*p.2.val,by
   have h1:=p.1.isLt;have h2:=p.2.isLt;rw[rP];omega⟩
 left_inv x:=by a1 Fin.ext;simp[bJ];omega
 right_inv p:=by
   ext
   . simp[bJ];have h1:=p.1.isLt;omega
   . simp;have h1:=p.1.isLt;omega
def aK {m:Nat} (A:Matrix (Fin 2) (Fin 2) ℂ) (B:Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
  Matrix (Fin (2 ^ (m+1))) (Fin (2 ^ (m+1))) ℂ :=
 Matrix.of fun x y =>
  A (aO m x).1 (aO m y).1*B (aO m x).2 (aO m y).2
lemma cd {m:Nat} (A₁ A₂:Matrix (Fin 2) (Fin 2) ℂ)
  (B₁ B₂:Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
  aK A₁ B₁*aK A₂ B₂=aK (A₁*A₂) (B₁*B₂):=by
 ext x y;s1[Matrix.mul_apply,aK,Matrix.of_apply];have ab:∑ z:Fin (2 ^ (m+1)),
   (A₁ (aO m x).1 (aO m z).1*B₁ (aO m x).2 (aO m z).2) *
   (A₂ (aO m z).1 (aO m y).1*B₂ (aO m z).2 (aO m y).2) =
   ∑ p:Fin 2 × Fin (2 ^ m),
    (A₁ (aO m x).1 p.1*A₂ p.1 (aO m y).1) *
    (B₁ (aO m x).2 p.2*B₂ p.2 (aO m y).2):=by
  e1 Fintype.sum_equiv (aO m) _ _ fun z=>by ring
 rw[ab,Fintype.sum_prod_type,sj]
lemma gM {m:Nat} (A:Matrix (Fin 2) (Fin 2) ℂ)
  (B:Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
  (aK A B).trace=A.trace*B.trace:=by
 s1[Matrix.trace,Matrix.diag,aK,Matrix.of_apply];have ab:∑ x:Fin (2 ^ (m+1)),
   A (aO m x).1 (aO m x).1*B (aO m x).2 (aO m x).2 =
   ∑ p:Fin 2 × Fin (2 ^ m),A p.1 p.1*B p.2 p.2 :=
  Fintype.sum_equiv (aO m) _ _ fun _=>rfl
 rw[ab,Fintype.sum_prod_type,sj]
lemma dr (m a:Nat) :
  ae (m+1) a =
   aK (aQ (ai (m+1) a 0))
    (Matrix.of fun x y:Fin (2 ^ m) =>
      ∏ k:Fin m,aQ (ai (m+1) a (k.val+1)) (bJ x.val k.val) (bJ y.val k.val)):=by
 ext x y;s1[ae,aK,Matrix.of_apply,Fin.prod_univ_succ,Fin.val_zero,Fin.val_succ,aO];congr 1;a1 q7 rfl;intro k _;have ab:∀ u:Nat,bJ (u / 2) k.val=bJ u (k.val+1):=by
  intro u;a1 Fin.ext;s1[bJ,qw,rP,ro]
 change aQ (ai (m+1) a (k.val+1)) (bJ x.val (k.val+1)) (bJ y.val (k.val+1)) =
     aQ (ai (m+1) a (k.val+1)) (bJ (x.val / 2) k.val) (bJ (y.val / 2) k.val)
 rw[ab x.val,ab y.val]
lemma lI (m q:Nat) :
  ae (m+1) (aU m q)=aK (aQ 0) (ae m q):=by
 rw[dr,cG];congr 1;ext x y;s1[ae,Matrix.of_apply];a1 q7 rfl;intro k _;rw[cH m q k.val k.isLt]
lemma lr (m:Nat) :
  ae (m+1) 1=aK (aQ 1) (1:Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ):=by
 have h:=dr m 1;have h0:ai (m+1) 1 0=1:=by
  a1 Fin.ext;s1[ai,sz,rg,sr,rX]
  have ax:1 < 2 ^ (m+1):=qv (by o1);rw[qq ax]
 have hk:∀ k:Fin m,ai (m+1) 1 (k.val+1)=0:=by
  intro k;a1 Fin.ext;s1[ai,Fin.val_zero];have ab:1 < 2 ^ (k.val+1):=qv (by o1);have ak:1 < 2 ^ (m+1+(k.val+1)):=qv (by o1);rw[qq ab,qq ak]
 rw[h,h0];congr 1;have:=fC m;rw[← this];ext x y;s1[ae,Matrix.of_apply];a1 q7 rfl;intro k _;rw[hk k,dd]
lemma i3 {m:Nat} (b0:Bool) {S:Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
   (hS:S ∈ bC m) :
   aK ((1 / 2:ℂ) • (aQ 0+(if b0 then (-1:ℂ) else 1) • aQ 1)) S ∈
     bC (m+1):=by
 rcases hS with ⟨g,⟨hcomm,hind,hneg⟩,rfl⟩;have bk:1 < 4 ^ (m+1):=by
   have:1<=4 ^ m:=qY _ _ (by d1)
   have:4 ^ (m+1)=4*4 ^ m:=by ring
   omega
 let g':Fin (m+1)->SignedPauliN (m+1) :=
   Fin.cons (b0,⟨1,bk⟩) (fun k=>((g k).1,⟨aU m (g k).2.val,dQ (g k).2.isLt⟩))
 have bm:(g' 0).toMatrix=aK ((if b0 then (-1:ℂ) else 1) • aQ 1) 1:=by
   cases b0 <;> simp[g',SignedPauliN.toMatrix,lr,aK]
   ext i j;simp
 have br:∀ k:Fin m,(g' k.succ).toMatrix=aK (aQ 0) (g k).toMatrix:=by
   intro k;cases hgk:(g k).1 <;> simp[g',SignedPauliN.toMatrix,hgk,lI,aK];ext i j;simp
 have hprod':∀ a:Fin (m+1)->Bool,
     aV g' a =
       aK (if a 0 then (if b0 then (-1:ℂ) else 1) • aQ 1 else aQ 0)
         (aV g (fun k=>a k.succ)):=by
   intro a;unfold aV;rw[List.ofFn_succ,q6];have bc:(List.ofFn fun k:Fin m=>if a k.succ then (g' k.succ).toMatrix else 1).prod =
       aK (aQ 0) (List.ofFn fun k:Fin m=>if a k.succ then (g k).toMatrix else 1).prod:=by
     have bs:∀ l:List (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ),
         (l.map (aK (aQ 0))).prod=aK (aQ 0) l.prod:=by
       intro l;induction l with
       | nil =>
         ext i j;s1[r6,List.prod_nil,aK,Matrix.of_apply,cx,Matrix.one_apply];by_cases h:i=j
         . subst h;simp
         . rw[sl h]
           by_cases h1:(aO m i).1=(aO m j).1
           . have h2:(aO m i).2 ≠ (aO m j).2:=by
               intro heq;x1 h ((aO m).injective (Prod.ext h1 heq))
             simp[h2]
           . simp[h1]
       | cons M Ms ih =>
         s1[qV,q6,ih,cd,n7,← cx]
     have bx:(List.ofFn fun k:Fin m=>if a k.succ then (g' k.succ).toMatrix else 1) =
         (List.ofFn fun k:Fin m=>if a k.succ then (g k).toMatrix else 1).map (aK (aQ 0)):=by
       rw[rZ];a1 rm <;> s1[r0,rS,rk];intro k _ _;cases ha':a (⟨k,by o1⟩:Fin m).succ
       . s1[qm,↓reduceIte]
         ext i j;s1[aK,Matrix.of_apply,cx,Matrix.one_apply];by_cases h:i=j
         . subst h;simp
         . rw[sl h]
           by_cases h1:(aO m i).1=(aO m j).1
           . have h2:(aO m i).2 ≠ (aO m j).2:=by
               intro heq;x1 h ((aO m).injective (Prod.ext h1 heq))
             simp[h2]
           . simp[h1]
       . s1[↓reduceIte,br]
     rw[bx,bs]
   rw[bc];cases a 0
   . s1[qm,↓reduceIte,qy]
   . s1[↓reduceIte,bm,cd,qy,cx,qT]
 have ak:(1:Matrix (Fin (2 ^ (m+1))) (Fin (2 ^ (m+1))) ℂ)=aK (aQ 0) 1:=by
   ext i j;s1[aK,Matrix.of_apply,cx,Matrix.one_apply];by_cases h:i=j
   . subst h;simp
   . rw[sl h]
     by_cases h1:(aO m i).1=(aO m j).1
     . have h2:(aO m i).2 ≠ (aO m j).2:=by
         intro heq;x1 h ((aO m).injective (Prod.ext h1 heq))
       simp[h2]
     . simp[h1]
 have hg':fy (m+1) g':=by
   e1 ⟨fun i j=>?_,fun a ha=>?_,fun a ha=>?_⟩
   . e1 Fin.cases ?_ (fun i'=>?_) i <;> e1 Fin.cases ?_ (fun j'=>?_) j
     . rfl
     . rw[bm,br,cd,cd,qy,qT,cx,qT,qy]
     . rw[bm,br,cd,cd,qy,qT,cx,qT,qy]
     . rw[br,br,cd,cd,hcomm i' j']
   . rw[hprod' a,ak] at ha
     cases ha0:a 0
     . s1[ha0,qm,↓reduceIte] at ha
       have az:aV g (fun k=>a k.succ)=1:=by
         ext x y;have a2:=congrFun (congrFun ha ((aO m).symm (0,x))) ((aO m).symm (0,y));dsimp only [aK,Matrix.of_apply] at a2;rw[qC,qC] at a2;simpa [cx] using a2
       have bi:=hind _ az;funext i;e1 Fin.cases ha0 (fun k=>congrFun bi k) i
     ·
       s1[ha0,↓reduceIte] at ha;have ab:=congrFun (congrFun ha ((aO m).symm (0,⟨0,by p1⟩)))
                              ((aO m).symm (0,⟨0,by p1⟩))
       simp[aK,aQ] at ab
   . rw[hprod' a] at ha
     cases ha0:a 0
     . s1[ha0,qm,↓reduceIte] at ha
       have az:aV g (fun k=>a k.succ)=-1:=by
         ext x y;have a2:=congrFun (congrFun ha ((aO m).symm (0,x))) ((aO m).symm (0,y));rw[ak] at a2;dsimp only [Matrix.neg_apply,aK,Matrix.of_apply] at a2;rw[qC,qC] at a2;simpa [cx] using a2
       x1 hneg _ az
     . s1[ha0,↓reduceIte] at ha
       have ab:=congrFun (congrFun ha ((aO m).symm (0,⟨0,by p1⟩)))
                              ((aO m).symm (0,⟨0,by p1⟩))
       rw[ak] at ab;simp[aK,aQ] at ab
 e1 ⟨g',hg',?_⟩
 unfold aT;let ax:(Fin (m+1)->Bool) ≃ Bool × (Fin m->Bool) :=
   { toFun:=fun a=>(a 0,fun k=>a k.succ)
     invFun:=fun p=>Fin.cons p.1 p.2
     left_inv:=fun a=>by funext i;e1 Fin.cases rfl (fun _=>rfl) i
     right_inv:=fun p=>by ext <;> rfl }
 have bz:∑ a:Fin (m+1)->Bool,aV g' a =
     aK (aQ 0+(if b0 then (-1:ℂ) else 1) • aQ 1)
       (∑ b:Fin m->Bool,aV g b):=by
   have h1:∑ a:Fin (m+1)->Bool,aV g' a =
       ∑ p:Bool × (Fin m->Bool),
         aK (if p.1 then (if b0 then (-1:ℂ) else 1) • aQ 1 else aQ 0) (aV g p.2) :=
     Fintype.sum_equiv ax _ _ fun a=>hprod' a
   rw[h1,Fintype.sum_prod_type,Fintype.sum_bool];ext i j;s1[Matrix.add_apply,ry,aK,Matrix.of_apply,
     Matrix.smul_apply,smul_eq_mul,qu,← qn]
   a1 qj rfl
   intro b _;s1[qm,↓reduceIte,Matrix.smul_apply,smul_eq_mul];ring
 rw[bz];ext i j;s1[aK,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,pow_succ];ring
theorem np (y:Fin 4->ℝ) (hy:bM 1 y) :
   ∑ a:Fin 4,(y a) ^ 2<=3:=by
 have a2:∀ (k:Fin 4),k ≠ 0->|y k|<=1:=by
   intro k hk;have bm:∀ (neg:Bool),
       (1 / 2:ℂ) • (1+(if neg then -ae 1 k.val else ae 1 k.val)) ∈ bC 1:=by
     intro neg;let g:Fin 1->SignedPauliN 1:=fun _=>(neg,k);have hg:fy 1 g:=by
       e1 ⟨fun i j=>by rw[Subsingleton.elim i j],fun a ha=>?_,fun a ha=>?_⟩
       . funext i;rw[Subsingleton.elim i 0]
         by_contra hne
         have b1:a 0=true:=by cases h:a 0 <;> simp_all
         have h1:aV g a=(g 0).toMatrix:=by simp[aV,List.ofFn_succ,b1]
         rw[h1] at ha;have ak:=sm Matrix.trace ha;have ax:(ae 1 k.val).trace=0:=by
           rw[eQ];have bc:k.val ≠ 0:=Fin.val_ne_of_ne hk;simp[bc]
         cases neg <;> simp[g,SignedPauliN.toMatrix,ax] at ak
       . by_cases b1:a 0=true
         . have h1:aV g a=(g 0).toMatrix:=by simp[aV,List.ofFn_succ,b1]
           rw[h1] at ha;have ak:=sm Matrix.trace ha;have ax:(ae 1 k.val).trace=0:=by
             rw[eQ];have bc:k.val ≠ 0:=Fin.val_ne_of_ne hk;simp[bc]
           cases neg <;> simp[g,SignedPauliN.toMatrix,ax] at ak
         . have br:a 0=false:=Bool.eq_false_iff.mpr b1
           have h1:aV g a=1:=by simp[aV,List.ofFn_succ,br]
           rw[h1] at ha;have ak:=sm Matrix.trace ha;simp at ak;norm_num at ak
     e1 ⟨g,hg,?_⟩
     unfold aT;have az:∑ a:Fin 1->Bool,aV g a=1+(g 0).toMatrix:=by
       let e:(Fin 1->Bool) ≃ Bool :=
         { toFun:=fun a=>a 0,invFun:=fun b _=>b,
           left_inv:=fun a=>by funext i;rw[Subsingleton.elim i 0],
           right_inv:=fun _=>rfl }
       rw[Fintype.sum_equiv e _ (fun b=>if b then (g 0).toMatrix else 1) (fun a=>by
         simp[aV,List.ofFn_succ,e]),Fintype.sum_bool]
       simp[add_comm]
     rw[az];simp[g,SignedPauliN.toMatrix]
   have bs:∀ (neg:Bool),(if neg then -y k else y k)<=1:=by
     intro neg;have b2:=hy.2 _ (bm neg);have ca:∀ a:Fin 4,aE 1 ((1 / 2:ℂ) • (1+(if neg then -ae 1 k.val else ae 1 k.val))) a =
         if a=0 then 1 else if a=k then (if neg then -1 else 1) else 0:=by
       intro a;unfold aE;rw[ql,add_mul,qy,Matrix.trace_smul,Matrix.trace_add,smul_eq_mul];have cp:=eQ (n:=1) a;have cs:=dx (n:=1) k a;by_cases b1:a=0
       . subst b1
         have bi:k ≠ 0:=hk;have cp':(ae 1 (0:Fin 4).val).trace=2:=by simpa using cp
         have cs':(ae 1 k.val*ae 1 (0:Fin 4).val).trace=0:=by simpa [bi] using cs
         cases neg
         . s1[qm,↓reduceIte,cp',cs',sr];norm_num
         . s1[↓reduceIte,rl,rx,cp',cs',neg_zero,sr];norm_num
       . have bx:a.val ≠ 0:=fun h=>b1 (Fin.ext h)
         have cp':(ae 1 a.val).trace=0:=by simpa [bx] using cp
         by_cases hak:a=k
         . subst hak
           have cs':(ae 1 a.val*ae 1 a.val).trace=2:=by simpa using cs
           cases neg
           . s1[qm,↓reduceIte,b1,cp',cs',st];norm_num
           . s1[↓reduceIte,b1,rl,rx,cp',cs',st];norm_num
         . have bi:k ≠ a:=Ne.symm hak
           have cs':(ae 1 k.val*ae 1 a.val).trace=0:=by simpa [bi] using cs
           cases neg
           . s1[qm,↓reduceIte,b1,hak,cp',cs',sr,so,rq]
           . s1[↓reduceIte,b1,hak,rl,rx,cp',cs',neg_zero,sr,so,rq]
     have az:∑ a:Fin 4,y a*(if a=0 then 1 else if a=k then (if neg then -1 else 1) else 0) =
         if neg then -y k else y k:=by
       rw[← qs _ _ (qk (0:Fin 4))];have c0:y 0=0:=hy.1;s1[↓reduceIte,su,c0,st];have bz:k ∈ Finset.univ.erase (0:Fin 4):=Finset.mem_erase.mpr ⟨hk,qk k⟩;rw[← qs _ _ bz];have bk:∑ a ∈ (Finset.univ.erase (0:Fin 4)).erase k,
           y a*(if a=0 then 1 else if a=k then (if neg then -1 else 1) else 0)=0:=by
         a1 qE
         intro a ha;have h1:=(Finset.mem_erase.mp ha).1;have h2:=(Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1;simp[h1,h2]
       rw[bk,sr,sl hk,sk rfl];cases neg <;> simp
     have b2':(∑ a:Fin 4,y a*(if a=0 then 1 else if a=k then (if neg then -1 else 1) else 0))<=1:=by
       simp_rw [ca] at b2;x1 b2
     rwa [az] at b2'
   have c1:=bs false;s1[qm,↓reduceIte] at c1;have c2:=bs true;s1[↓reduceIte] at c2;x1 abs_le.mpr ⟨by linarith,c1⟩
 rw[Fin.sum_univ_four];have h0:y 0=0:=hy.1;have h1:(y 1) ^ 2<=1:=by have:=a2 1 (by d1);nlinarith [abs_le.mp this]
 have h2:(y 2) ^ 2<=1:=by have:=a2 2 (by d1);nlinarith [abs_le.mp this]
 have h3:(y 3) ^ 2<=1:=by have:=a2 3 (by d1);nlinarith [abs_le.mp this]
 rw[h0];linarith
def bK (m:Nat) (c_sub:ℝ) (y:Fin (4 ^ (m+1))->ℝ):ℝ :=
 c_sub*(1 - y ⟨1,by
  have:1<=4 ^ m:=qY _ _ (by d1)
  have:4 ^ (m+1)=4*4 ^ m:=by ring
  omega⟩) ^ 2 -
 ∑ q ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ m)),
  (y ⟨aU m q.val,dQ q.isLt⟩ +
   y ⟨aU m q.val+1,by
    have ak:=dQ q.isLt;have ax:=bP m q.val;have ab:4 ^ (m+1) % 2=0:=by
     have:4 ^ (m+1)=2*(2*4 ^ m):=by ring
     rw[this];x1 rf 2 _
    omega⟩) ^ 2
lemma fR {m:Nat} {y:Fin (4 ^ (m+1))->ℝ} (hy:bM (m+1) y) :
   0<=1 - (y ⟨1,by
     have:1<=4 ^ m:=qY _ _ (by d1)
     have:4 ^ (m+1)=4*4 ^ m:=by ring
     omega⟩) ^ 2:=by
 have bc:∀ c0:Bool,(if c0 then -y ⟨1,by
     have:1<=4 ^ m:=qY _ _ (by d1)
     have:4 ^ (m+1)=4*4 ^ m:=by ring
     omega⟩ else y ⟨1,by
     have:1<=4 ^ m:=qY _ _ (by d1)
     have:4 ^ (m+1)=4*4 ^ m:=by ring
     omega⟩)<=1:=by
   intro c0;let Ex (x:Fin (2 ^ m)):Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
     Matrix.of fun i j=>if i=x/\j=x then (1:ℂ) else 0
   have bm:∀ x:Fin (2 ^ m),
       ∑ a:Fin (4 ^ (m+1)),y a *
         aE (m+1) (aK ((1 / 2:ℂ) • (aQ 0+(if c0 then (-1:ℂ) else 1) • aQ 1)) (Ex x)) a<=1 :=
     fun x=>hy.2 _ (i3 c0 (gt m x))
   have az:(∑ x:Fin (2 ^ m),∑ a:Fin (4 ^ (m+1)),y a *
         aE (m+1) (aK ((1 / 2:ℂ) • (aQ 0+(if c0 then (-1:ℂ) else 1) • aQ 1)) (Ex x)) a) <=
       (2 ^ m:ℝ):=by
     calc _<=∑ _x:Fin (2 ^ m),(1:ℝ):=rU fun x _=>bm x
       _ = (2 ^ m:ℝ):=by simp
   have a0:∑ x:Fin (2 ^ m),Ex x=1:=by
     ext i j;s1[ry,Ex,Matrix.of_apply,Matrix.one_apply];by_cases hij:i=j
     . subst hij;simp
     . rw[sl hij];a1 qE;intro x _
       have:¬(i=x/\j=x):=fun ⟨h1,h2⟩=>hij (h1.trans h2.symm)
       simp[this]
   have br:(∑ x:Fin (2 ^ m),∑ a:Fin (4 ^ (m+1)),y a *
         aE (m+1) (aK ((1 / 2:ℂ) • (aQ 0+(if c0 then (-1:ℂ) else 1) • aQ 1)) (Ex x)) a) =
       ∑ a:Fin (4 ^ (m+1)),y a *
         aE (m+1) (aK ((1 / 2:ℂ) • (aQ 0+(if c0 then (-1:ℂ) else 1) • aQ 1)) 1) a:=by
     rw[qJ];a1 qj rfl;intro a _;rw[← qu];congr 1;unfold aE;rw[← rn,← qB,← qz];congr 2;have bi:∑ x:Fin (2 ^ m),aK ((1 / 2:ℂ) • (aQ 0+(if c0 then (-1:ℂ) else 1) • aQ 1)) (Ex x) =
         aK ((1 / 2:ℂ) • (aQ 0+(if c0 then (-1:ℂ) else 1) • aQ 1)) 1:=by
       ext i j;s1[ry,aK,Matrix.of_apply,← qu];congr 1;have:=congrFun (congrFun a0 (aO m i).2) (aO m j).2;simpa [ry] using this
     rw[bi]
   rw[br] at az;have bk:∀ a:Fin (4 ^ (m+1)),
       aE (m+1) (aK ((1 / 2:ℂ) • (aQ 0+(if c0 then (-1:ℂ) else 1) • aQ 1)) 1) a =
       if a.val=0 then (2 ^ m:ℝ)
       else if a.val=1 then (if c0 then -(2 ^ m:ℝ) else (2 ^ m:ℝ))
       else 0:=by
     intro a;unfold aE;rw[dr,cd,gM,qy];have b2:(Matrix.of fun x y:Fin (2 ^ m) =>
         ∏ k:Fin m,aQ (ai (m+1) a.val (k.val+1)) (bJ x.val k.val) (bJ y.val k.val)).trace =
         ∏ k:Fin m,(aQ (ai (m+1) a.val (k.val+1))).trace:=mz _
     rw[b2];have ca:(((1 / 2:ℂ) • (aQ 0+(if c0 then (-1:ℂ) else 1) • aQ 1)) *
         aQ (ai (m+1) a.val 0)).trace =
         if ai (m+1) a.val 0=0 then 1
         else if ai (m+1) a.val 0=1 then (if c0 then -1 else 1)
         else 0:=by
       have hd:=ai (m+1) a.val 0;have ak:∀ (d:Fin 4),
           (((1 / 2:ℂ) • (aQ 0+(if c0 then (-1:ℂ) else 1) • aQ 1))*aQ d).trace =
           if d=0 then 1 else if d=1 then (if c0 then -1 else 1) else 0:=by
         intro d;fin_cases d <;> cases c0 <;>
           simp[aQ,Matrix.trace,Fin.sum_univ_two] <;> norm_num
       x1 ak (ai (m+1) a.val 0)
     rw[ca];by_cases ha0:a.val=0
     . s1[ha0,↓reduceIte,dd,gy,rV,
         q3,Fintype.card_fin,sv]
       norm_cast
     . by_cases ha1:a.val=1
       . have c1:ai (m+1) 1 0=1:=by
           a1 Fin.ext;s1[ai,sz,rg,sr,rX]
           rw[qq (qv (by o1))]
         have c2:∀ k:Fin m,ai (m+1) 1 (k.val+1)=0:=by
           intro k;a1 Fin.ext;s1[ai,Fin.val_zero];rw[qq (qv (by o1)),
               qq (qv (by o1))]
         s1[ha1,↓reduceIte,c1,c2,gy,rV,
           q3,Fintype.card_fin]
         cases c0 <;> (simp;norm_cast)
       . s1[ha0,ha1,↓reduceIte]
         by_cases c1:ai (m+1) a.val 0=0 ∨ ai (m+1) a.val 0=1
         . have da:∃ k:Fin m,ai (m+1) a.val (k.val+1) ≠ 0:=by
             by_contra hall;push Not at hall
             have cp:a.val < 2:=by
               have bs:(a.val / 2 ^ (m+1)) % 2=0:=by
                 rcases c1 with h | h <;> (have:=sm Fin.val h;simp[ai] at this;omega)
               have ax:∀ t:Nat,1<=t->a.val.testBit t=false:=by
                 intro t ht;by_cases ht1:t < m+1
                 . have h:=sm Fin.val (hall ⟨t - 1,by o1⟩)
                   s1[ai,Fin.val_zero,show t - 1+1=t by o1] at h
                   rw[Nat.testBit_eq_decide_div_mod_eq];simp;omega
                 . by_cases ht2:t=m+1
                   . subst ht2;rw[Nat.testBit_eq_decide_div_mod_eq];simp[bs]
                   . by_cases ht3:t < 2*(m+1)
                     . have h:=sm Fin.val (hall ⟨t - m - 2,by o1⟩)
                       s1[ai,Fin.val_zero,show m+1+(t - m - 2+1)=t by o1] at h
                       rw[Nat.testBit_eq_decide_div_mod_eq];simp;omega
                     . have db:a.val < 2 ^ (2*(m+1)):=by
                         have:(4:Nat) ^ (m+1)=2 ^ (2*(m+1)):=by rw[pow_mul];norm_num
                         omega
                       x1 Nat.testBit_lt_two_pow (lt_of_lt_of_le db (rd (by d1) (by o1)))
               have bx:a.val < 2 ^ 1:=by
                 by_contra hge
                 have dp:a.val / 2 ≠ 0:=by o1
                 have a2:∃ t,(a.val / 2).testBit t=true:=by
                   by_contra hall_b;push Not at hall_b
                   a1 dp;a1 qA;intro t;simp[hall_b t]
                 rcases a2 with ⟨t,ht⟩;have h1:=ax (t+1) (by o1);rw[Nat.testBit_succ] at h1;rw[show a.val / 2=a.val >>> 1 by rw[rz]] at ht
                 simp_all
               omega
             omega
           rcases da with ⟨k,hk⟩;have ds:∏ j:Fin m,(aQ (ai (m+1) a.val (j.val+1))).trace=0 :=
             rA (qk k) (by rw[gy,sl hk])
           rw[ds,so,rq]
         . push Not at c1
           simp[c1.1,c1.2]
   simp_rw [bk] at az;let cs:Fin (4 ^ (m+1)):=⟨1,by
     have:1<=4 ^ m:=qY _ _ (by d1)
     have:4 ^ (m+1)=4*4 ^ m:=by ring
     omega⟩
   have ab:∑ a:Fin (4 ^ (m+1)),y a *
       (if a.val=0 then (2 ^ m:ℝ) else if a.val=1 then (if c0 then -(2 ^ m:ℝ) else (2 ^ m:ℝ)) else 0) =
       (2 ^ m:ℝ)*(if c0 then -y cs else y cs):=by
     rw[← qs _ _ (qk (⟨0,by p1⟩:Fin (4 ^ (m+1))))];s1[↓reduceIte,hy.1,sp,st];have bz:cs ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ (m+1))) :=
       Finset.mem_erase.mpr ⟨by intro h;have:=sm Fin.val h;simp[cs] at this,qk _⟩
     rw[← qs _ _ bz];have b0:∑ a ∈ (Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ (m+1)))).erase cs,
         y a*(if a.val=0 then (2 ^ m:ℝ) else if a.val=1 then (if c0 then -(2 ^ m:ℝ) else (2 ^ m:ℝ)) else 0)=0:=by
       a1 qE
       intro a ha;have h1:a.val ≠ 1:=fun h=>(Finset.mem_erase.mp ha).1 (Fin.ext h);have h0:a.val ≠ 0:=fun h=>(Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h);simp[h0,h1]
     rw[b0,sr];s1[cs,one_ne_zero,↓reduceIte];cases c0 <;> simp <;> ring
   rw[ab] at az;have b1:(0:ℝ) < (2 ^ m:ℝ):=by p1
   nlinarith
 have hp:=bc false;simp at hp;have hn:=bc true;simp at hn;nlinarith
lemma kG {m:Nat} {c_sub:ℝ} (ds:0<=c_sub)
   (hz:∀ v:Fin (4 ^ m)->ℝ,bM m v->∑ q:Fin (4 ^ m),(v q) ^ 2<=c_sub)
   {y:Fin (4 ^ (m+1))->ℝ} (hy:bM (m+1) y) :
   0<=bK m c_sub y:=by
 let hf:Fin (4 ^ (m+1)):=⟨1,by
   have:1<=4 ^ m:=qY _ _ (by d1)
   have:4 ^ (m+1)=4*4 ^ m:=by ring
   omega⟩
 have hh:=fR hy;have a2:0<=1 - y hf:=by nlinarith
 let mkA (q:Fin (4 ^ m)):Fin (4 ^ (m+1)):=⟨aU m q.val,dQ q.isLt⟩;let mkB (q:Fin (4 ^ m)):Fin (4 ^ (m+1)):=⟨aU m q.val+1,by
   have ab:=dQ q.isLt;have hA:=bP m q.val;have hi:4 ^ (m+1) % 2=0:=by
     have:4 ^ (m+1)=2*(2*4 ^ m):=by ring
     rw[this];x1 rf 2 _
   omega⟩
 let v:Fin (4 ^ m)->ℝ:=fun q=>if q.val=0 then 0 else y (mkA q)+y (mkB q)
 have du:∀ S ∈ bC m,∑ q:Fin (4 ^ m),v q*aE m S q<=1 - y hf:=by
   intro S hS;have hj:S.trace=1:=by rcases hS with ⟨g,hg,rfl⟩;x1 (d0 hg).2.2.1
   have dv:=hy.2 _ (i3 false hS);have bm:∀ a:Fin (4 ^ (m+1)),
       aE (m+1) (aK ((1 / 2:ℂ) • (aQ 0+(1:ℂ) • aQ 1)) S) a =
       if ai (m+1) a.val 0=0 ∨ ai (m+1) a.val 0=1 then
         ((S*Matrix.of fun x y:Fin (2 ^ m) =>
           ∏ k:Fin m,aQ (ai (m+1) a.val (k.val+1)) (bJ x.val k.val) (bJ y.val k.val)).trace).re
       else 0:=by
     intro a;unfold aE;rw[dr,cd,gM];have hk:(((1 / 2:ℂ) • (aQ 0+(1:ℂ) • aQ 1))*aQ (ai (m+1) a.val 0)).trace =
         if ai (m+1) a.val 0=0 ∨ ai (m+1) a.val 0=1 then 1 else 0:=by
       have hB:∀ d:Fin 4,(((1 / 2:ℂ) • (aQ 0+(1:ℂ) • aQ 1))*aQ d).trace =
           if d=0 ∨ d=1 then 1 else 0:=by
         intro d;fin_cases d <;> simp[aQ,Matrix.trace,Fin.sum_univ_two] <;> norm_num
       x1 hB (ai (m+1) a.val 0)
     rw[hk];split_ifs <;> simp
   let az:Fin (4 ^ (m+1)) ≃ Fin 4 × Fin (4 ^ m) :=
     { toFun:=fun a =>
         (ai (m+1) a.val 0,
          ⟨((a.val / 2) % 2 ^ m)+((a.val / 2 ^ (m+2)) % 2 ^ m)*2 ^ m,by
            have h1:(a.val / 2) % 2 ^ m < 2 ^ m:=qp _ (by p1);have h2:(a.val / 2 ^ (m+2)) % 2 ^ m < 2 ^ m:=qp _ (by p1);have h4:4 ^ m=2 ^ m*2 ^ m:=by rw[← mul_pow];norm_num
            have ak:((a.val / 2 ^ (m+2)) % 2 ^ m)*2 ^ m<=(2 ^ m - 1)*2 ^ m :=
              q5 _ (rN h2)
            have bi:1<=2 ^ m:=rB;have h3:(2 ^ m - 1)*2 ^ m+2 ^ m=2 ^ m*2 ^ m:=by zify [bi];ring
            omega⟩)
       invFun:=fun p =>
         ⟨aU m p.2.val+(p.1.val % 2)+(p.1.val / 2)*2 ^ (m+1),by
           have h1:=p.1.isLt;have hq:=p.2.isLt;have br:4 ^ m=2 ^ m*2 ^ m:=by rw[← mul_pow];norm_num
           have hl:4 ^ (m+1)=4*(2 ^ m*2 ^ m):=by rw[← br];ring
           have hm:p.2.val / 2 ^ m < 2 ^ m:=by rw[q1 (by p1)];omega
           have hn:p.2.val % 2 ^ m < 2 ^ m:=qp _ (by p1);unfold aU;have bs:2 ^ (m+1)=2*2 ^ m:=by ring
           have bx:2 ^ (m+2)=4*2 ^ m:=by ring
           rw[bs,bx];have ak:(p.2.val / 2 ^ m)*(4*2 ^ m)<=(2 ^ m - 1)*(4*2 ^ m) :=
             q5 _ (rN hm)
           have bi:1<=2 ^ m:=rB;have h3:(2 ^ m - 1)*(4*2 ^ m)+4*2 ^ m=4*(2 ^ m*2 ^ m):=by zify [bi];ring
           have bz:p.1.val / 2<=1:=by o1
           have hp:(p.1.val / 2)*(2*2 ^ m)<=1*(2*2 ^ m):=q5 _ bz;omega⟩
       left_inv:=fun a=>by
         a1 Fin.ext;a1 qA;intro t
         s1[ai,aU];have hH:a.val < 2 ^ (2*(m+1)):=by
           have:4 ^ (m+1)=2 ^ (2*(m+1)):=by rw[pow_mul];norm_num
           omega
         set x0:=a.val % 2
         set xr:=(a.val / 2) % 2 ^ m
         set z0:=(a.val / 2 ^ (m+1)) % 2
         set zr:=(a.val / 2 ^ (m+2)) % 2 ^ m
         have hM:xr < 2 ^ m:=qp _ (by p1);have hP:zr < 2 ^ m:=qp _ (by p1);have hU:x0 < 2:=qp _ (by d1);have hV:z0 < 2:=qp _ (by d1);have bk:a.val=x0+2*xr+z0*2 ^ (m+1)+zr*2 ^ (m+2):=by
           have h1:a.val=x0+2*(a.val / 2):=by o1
           have h2:a.val / 2=xr+2 ^ m*((a.val / 2) / 2 ^ m):=by
             have:=ra (a.val / 2) (2 ^ m);omega
           have h3:(a.val / 2) / 2 ^ m=a.val / 2 ^ (m+1):=by
             rw[qw,show 2*2 ^ m=2 ^ (m+1) by ring]
           have h4:a.val / 2 ^ (m+1)=z0+2*((a.val / 2 ^ (m+1)) / 2):=by o1
           have h5:(a.val / 2 ^ (m+1)) / 2=a.val / 2 ^ (m+2):=by
             rw[qw,show 2 ^ (m+1)*2=2 ^ (m+2) by ring]
           have h6:a.val / 2 ^ (m+2) < 2 ^ m:=by
             rw[q1 (by p1)];have:2 ^ m*2 ^ (m+2)=2 ^ (2*(m+1)):=by rw[← pow_add];congr 1;omega
             omega
           have h7:zr=a.val / 2 ^ (m+2):=qW h6;have bs:2 ^ (m+1)=2*2 ^ m:=by ring
           have bx:2 ^ (m+2)=4*2 ^ m:=by ring
           rw[h1,h2,h3,h4,h5,← h7,bs,bx];ring
         have b0:(xr+zr*2 ^ m) % 2 ^ m=xr:=by
           rw[qZ,qW hM]
         have b1:(xr+zr*2 ^ m) / 2 ^ m=zr:=by
           rw[qF _ _ (by p1),qq hM,st]
         have b2:(x0+2*z0) % 2=x0:=by o1
         have ca:(x0+2*z0) / 2=z0:=by o1
         s1[sz,rg];change Nat.testBit (((xr+zr*2 ^ m) % 2 ^ m)*2+((xr+zr*2 ^ m) / 2 ^ m)*2 ^ (m+2) +
             (x0+2*z0) % 2+((x0+2*z0) / 2)*2 ^ (m+1)) t=Nat.testBit a.val t
         rw[b0,b1,b2,ca];congr 1;rw[bk];ring
       right_inv:=fun p=>by
         rcases p with ⟨d,q⟩;have hd:d.val < 4:=d.isLt;have hq:q.val < 4 ^ m:=q.isLt;have br:4 ^ m=2 ^ m*2 ^ m:=by rw[← mul_pow];norm_num
         have hY:q.val % 2 ^ m < 2 ^ m:=qp _ (by p1);have h0:q.val / 2 ^ m < 2 ^ m:=by rw[q1 (by p1)];omega
         set Nval:=aU m q.val+d.val % 2+d.val / 2*2 ^ (m+1)
         have hr:2 ^ (m+1)=2*2 ^ m:=by ring
         have hs:2 ^ (m+2)=4*2 ^ m:=by ring
         have hN:Nval=(d.val % 2)+2*(q.val % 2 ^ m)+(d.val / 2)*2 ^ (m+1)+(q.val / 2 ^ m)*2 ^ (m+2):=by
           dsimp [Nval,aU];ring
         ext
         . s1[ai,sz,rg,sr]
           have h1:Nval % 2=d.val % 2:=by
             have bc:Nval=(d.val % 2)+((q.val % 2 ^ m)+(d.val / 2)*2 ^ m+(q.val / 2 ^ m)*2 ^ (m+1))*2:=by
               rw[hN,hr,hs];ring
             rw[bc,qZ];omega
           have h2:(Nval / 2 ^ (m+1)) % 2=d.val / 2:=by
             have ab:d.val % 2+2*(q.val % 2 ^ m) < 2 ^ (m+1):=by rw[hr];omega
             have bc:Nval=(d.val % 2+2*(q.val % 2 ^ m))+(d.val / 2+2*(q.val / 2 ^ m))*2 ^ (m+1):=by
               rw[hN,hs,hr];ring
             rw[bc,qF _ _ (by p1),qq ab,st];omega
           change Nval % 2+2*((Nval / 2 ^ (m+1)) % 2)=d.val;rw[h1,h2];omega
         . change (Nval / 2) % 2 ^ m+((Nval / 2 ^ (m+2)) % 2 ^ m)*2 ^ m=q.val
           have h1:(Nval / 2) % 2 ^ m=q.val % 2 ^ m:=by
             have bc:Nval=(d.val % 2)+((q.val % 2 ^ m)+(d.val / 2+2*(q.val / 2 ^ m))*2 ^ m)*2:=by
               rw[hN,hr,hs];ring
             have ab:d.val % 2 < 2:=by o1
             rw[bc,qF _ _ (by d1),qq ab,st,
                 qZ,qW hY]
           have h2:(Nval / 2 ^ (m+2)) % 2 ^ m=q.val / 2 ^ m:=by
             have ab:d.val % 2+2*(q.val % 2 ^ m)+d.val / 2*2 ^ (m+1) < 2 ^ (m+2):=by
               have bz:d.val / 2<=1:=by o1
               have ax:d.val / 2*(2*2 ^ m)<=1*(2*2 ^ m):=q5 _ bz;rw[hr,hs];omega
             rw[hN,qF _ _ (by p1),qq ab,st,
                 qW h0]
           rw[h1,h2];have:=ra q.val (2 ^ m);linarith }
   have a0:∑ a:Fin (4 ^ (m+1)),y a *
       aE (m+1) (aK ((1 / 2:ℂ) • (aQ 0+(1:ℂ) • aQ 1)) S) a =
       y hf+∑ q:Fin (4 ^ m),v q*aE m S q:=by
     have hu:=Fintype.sum_equiv az
       (fun a=>y a*aE (m+1) (aK ((1 / 2:ℂ) • (aQ 0+(1:ℂ) • aQ 1)) S) a)
       (fun p=>y (az.symm p) *
         aE (m+1) (aK ((1 / 2:ℂ) • (aQ 0+(1:ℂ) • aQ 1)) S) (az.symm p))
       (fun a=>by simp)
     rw[hu,Fintype.sum_prod_type,Fin.sum_univ_four];have cp:∀ d:Fin 4,∀ q:Fin (4 ^ m),ai (m+1) (az.symm (d,q)).val 0=d:=fun d q=>by
       have:=sm Prod.fst (az.apply_symm_apply (d,q))
       simpa [az] using this
     have cs:∑ q:Fin (4 ^ m),y (az.symm (2,q)) *
         aE (m+1) (aK ((1 / 2:ℂ) • (aQ 0+(1:ℂ) • aQ 1)) S) (az.symm (2,q))=0:=by
       a1 qE;intro q _
       rw[bm,cp 2 q];simp
     have c0:∑ q:Fin (4 ^ m),y (az.symm (3,q)) *
         aE (m+1) (aK ((1 / 2:ℂ) • (aQ 0+(1:ℂ) • aQ 1)) S) (az.symm (3,q))=0:=by
       a1 qE;intro q _
       rw[bm,cp 3 q];simp
     rw[cs,c0,sr,sr];have eq:∀ q:Fin (4 ^ m),az.symm (0,q)=mkA q:=fun q=>by
       a1 Fin.ext;simp[az,mkA]
     have fl:∀ q:Fin (4 ^ m),az.symm (1,q)=mkB q:=fun q=>by
       a1 Fin.ext;simp[az,mkB]
     have h8:∀ q:Fin (4 ^ m),
         aE (m+1) (aK ((1 / 2:ℂ) • (aQ 0+(1:ℂ) • aQ 1)) S) (mkA q)=aE m S q:=by
       intro q;rw[bm,show ai (m+1) (mkA q).val 0=0 from cG m q.val];s1[true_or,↓reduceIte,aE];congr 3;ext x y;s1[ae,Matrix.of_apply];a1 q7 rfl;intro k _;rw[cH m q.val k.val k.isLt]
     have ih:∀ q:Fin (4 ^ m),
         aE (m+1) (aK ((1 / 2:ℂ) • (aQ 0+(1:ℂ) • aQ 1)) S) (mkB q)=aE m S q:=by
       intro q;rw[bm,show ai (m+1) (mkB q).val 0=1 from cz m q.val];s1[or_true,↓reduceIte,aE];congr 3;ext x y;s1[ae,Matrix.of_apply];a1 q7 rfl;intro k _;rw[dc m q.val k.val k.isLt]
     simp_rw [eq,fl,h8,ih,← qn];rw[← qs _ _ (qk (⟨0,by p1⟩:Fin (4 ^ m)))];conv_rhs =>
       rw[← qs (s:=Finset.univ) (f:=fun q:Fin (4 ^ m)=>v q*aE m S q)
             (qk (⟨0,by p1⟩:Fin (4 ^ m)))]
     have hv:mkA ⟨0,by p1⟩=⟨0,by p1⟩:=by a1 Fin.ext;simp[mkA,aU]
     have hw:mkB ⟨0,by p1⟩=hf:=by a1 Fin.ext;simp[mkB,aU,hf]
     have hx:aE m S ⟨0,by p1⟩=1:=by rw[gk,hj];simp
     rw[hv,hw,hx,hy.1];s1[su,st,v,↓reduceIte];congr 1;a1 qj rfl;intro q hq;have c1:q.val ≠ 0:=fun h=>(Finset.mem_erase.mp hq).1 (Fin.ext h);s1[c1,↓reduceIte];ring
   s1[qm,↓reduceIte] at dv;rw[a0] at dv;linarith
 unfold bK;have go:∑ q ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ m)),
     (y (mkA q)+y (mkB q)) ^ 2=∑ q:Fin (4 ^ m),(v q) ^ 2:=by
   rw[← qs _ _ (qk (⟨0,by p1⟩:Fin (4 ^ m)))];s1[v,↓reduceIte,ne_eq,OfNat.ofNat_ne_zero,sn,zero_pow,st];a1 qj rfl;intro q hq;have c1:q.val ≠ 0:=fun h=>(Finset.mem_erase.mp hq).1 (Fin.ext h);simp[c1]
 rw[go];by_cases ht:1 - y hf=0;·
   rw[ht];s1[ne_eq,OfNat.ofNat_ne_zero,sn,zero_pow,so,zero_sub,neg_nonneg];by_contra bi;push Not at bi;let R:ℝ:=Real.sqrt ((c_sub+1) / ∑ q:Fin (4 ^ m),(v q) ^ 2);have ha:0 < R:=Real.sqrt_pos.mpr (div_pos (by linarith) bi);have c2:bM m (fun q=>R*v q):=by
     e1 ⟨by simp[v],fun S hS=>?_⟩
     have ak:=du S hS;rw[ht] at ak;have ax:∑ q:Fin (4 ^ m),R*v q*aE m S q=R*∑ q:Fin (4 ^ m),v q*aE m S q:=by
       rw[qu];a1 qj rfl;intro q _;ring
     rw[ax];nlinarith
   have da:=hz _ c2;have db:∑ q:Fin (4 ^ m),(R*v q) ^ 2=R ^ 2*∑ q:Fin (4 ^ m),(v q) ^ 2:=by
     rw[qu];a1 qj rfl;intro q _;ring
   rw[db,Real.sq_sqrt (le_of_lt (div_pos (by linarith) bi)),
       div_mul_cancel₀ _ (sy bi)] at da
   linarith
 . have dp:0 < 1 - y hf:=lt_of_le_of_ne a2 (Ne.symm ht)
   let t:=1 - y hf;have hb:bM m (fun q=>(1 / t)*v q):=by
     e1 ⟨by simp[v],fun S hS=>?_⟩
     have ak:=du S hS;have ax:∑ q:Fin (4 ^ m),(1 / t)*v q*aE m S q =
         (1 / t)*∑ q:Fin (4 ^ m),v q*aE m S q:=by
       rw[qu];a1 qj rfl;intro q _;ring
     rw[ax]
     calc (1 / t)*∑ q:Fin (4 ^ m),v q*aE m S q
         <= (1 / t)*t:=sC ak (by p1)
       _ = 1:=one_div_mul_cancel (sy dp)
   have da:=hz _ hb;have db:∑ q:Fin (4 ^ m),((1 / t)*v q) ^ 2=(1 / t ^ 2)*∑ q:Fin (4 ^ m),(v q) ^ 2:=by
     rw[qu];a1 qj rfl;intro q _;rw[mul_pow,one_div,one_div,inv_pow]
   rw[db] at da;have it:0 < t ^ 2:=sq_pos_of_pos dp;have hc:=sC da (le_of_lt it);rw[← mul_assoc,mul_one_div_cancel (sy it),sv] at hc;linarith
end RecursiveConstraints
section FastArith
abbrev bA:=Bool × Nat
def a6 (s:bA):ℝ :=
 if s.1 then -(s.2:ℝ) else (s.2:ℝ)
def ll (a b:bA):bA :=
 (xor a.1 b.1,a.2*b.2)
lemma lZ (a b:bA):a6 (ll a b)=a6 a*a6 b:=by
 rcases a with ⟨sa,ma⟩;rcases b with ⟨sb,mb⟩;cases sa <;> cases sb <;> simp[a6,ll]
abbrev c6:=Nat × Nat
def an (a:c6):ℝ :=
 (a.1:ℝ) - (a.2:ℝ)
def cN:c6:=(0,0)
def fM (a b:c6):c6:=(a.1+b.1,a.2+b.2)
def lm (a:c6):c6:=(a.2,a.1)
def qc (a:c6) (neg:Bool) (mag:Nat):c6 :=
 if neg then (a.1,a.2+mag) else (a.1+mag,a.2)
def af (s:bA):c6 :=
 if s.1 then (0,s.2) else (s.2,0)
def am (k:Nat) (a:c6):c6 :=
 (k*a.1,k*a.2)
def f9 (s:bA) (a:c6):c6 :=
 if s.1 then (s.2*a.2,s.2*a.1) else (s.2*a.1,s.2*a.2)
def pC (a b:c6):Bool :=
 (a.1+b.2).beq (b.1+a.2)
def gN (a:c6):Bool :=
 a.1.beq a.2
def od (a:c6):Nat :=
 if a.1.ble a.2 then a.2 - a.1 else a.1 - a.2
def n6 (a:c6) (m:Nat):Bool :=
 (a.2+m).ble a.1
lemma dO:an cN=0:=by
 simp[an,cN]
lemma eK (a b:c6):an (fM a b)=an a+an b:=by
 simp[an,fM];ring
lemma jg (a:c6):an (lm a)=-an a:=by
 simp[an,lm]
lemma ck (s:bA):an (af s)=a6 s:=by
 rcases s with ⟨neg,mag⟩;cases neg <;> simp[an,af,a6]
lemma eP (k:Nat) (a:c6) :
  an (am k a)=(k:ℝ)*an a:=by
 simp[an,am];ring
lemma l4 (s:bA) (a:c6) :
  an (f9 s a)=a6 s*an a:=by
 rcases s with ⟨neg,mag⟩;cases neg <;> simp[an,f9,a6] <;> ring
lemma ln {a b:c6} (h:pC a b=true):an a=an b:=by
 have ab:a.1+b.2=b.1+a.2:=rs h;have hr:(a.1:ℝ)+(b.2:ℝ)=(b.1:ℝ)+(a.2:ℝ):=by exact_mod_cast ab
 unfold an;linarith
lemma iy {a:c6} (h:gN a=true):an a=0:=by
 have ab:a.1=a.2:=rs h;simp[an,ab]
lemma nn (a:c6):|an a| = (od a:ℝ):=by
 unfold an od;by_cases h:a.1<=a.2
 . have hb:a.1.ble a.2=true:=Nat.ble_eq.mpr h
   s1[hb,↓reduceIte];have hr:(a.1:ℝ)<=(a.2:ℝ):=Nat.cast_le.mpr h;rw[abs_of_nonpos (by linarith),Nat.cast_sub h];ring
 . have hb:a.1.ble a.2=false:=by
     cases hc:a.1.ble a.2
     . rfl
     . exfalso;x1 h (Nat.ble_eq.mp hc)
   s1[hb,qm,↓reduceIte];have ab:a.2<=a.1:=by o1
   have hr:(a.2:ℝ)<=(a.1:ℝ):=Nat.cast_le.mpr ab;rw[abs_of_nonneg (by linarith),Nat.cast_sub ab]
lemma l5 {a:c6} {m:Nat} (h:n6 a m=true) :
  (m:ℝ)<=an a:=by
 have ab:a.2+m<=a.1:=Nat.ble_eq.mp h;have hr:(a.2:ℝ)+(m:ℝ)<=(a.1:ℝ):=by exact_mod_cast ab
 unfold an;linarith
inductive IdxTree (α:Type)
 | leaf (v:α)
 | node (l r:IdxTree α)
def IdxTree.HasDepth {α:Type}:Nat->IdxTree α->Prop
 | 0,.leaf _=>True
 | d+1,.node l r=>l.HasDepth d/\r.HasDepth d
 | _,_=>False
def IdxTree.const {α:Type} (v:α):Nat->IdxTree α
 | 0=>.leaf v
 | d+1=>let sub:=IdxTree.const v d;.node sub sub
def IdxTree.get {α:Type} (default:α):IdxTree α->Nat->α
 | .leaf v,_=>v
 | .node l r,idx =>
   if (idx % 2).beq 0 then l.get default (idx / 2)
   else r.get default (idx / 2)
def IdxTree.update {α:Type} (f:α->α):IdxTree α->Nat->IdxTree α
 | .leaf v,_=>.leaf (f v)
 | .node l r,idx =>
   if (idx % 2).beq 0 then .node (l.update f (idx / 2)) r
   else .node l (r.update f (idx / 2))
def IdxTree.zipWith {α:Type} (f:α->α->α):IdxTree α->IdxTree α->IdxTree α
 | .leaf a,.leaf b=>.leaf (f a b)
 | .node l1 r1,.node l2 r2=>.node (l1.zipWith f l2) (r1.zipWith f r2)
 | t,_=>t
lemma IdxTree.const_hasDepth {α:Type} (v:α) (d:Nat) :
   (IdxTree.const v d).HasDepth d:=by
 induction d with
 | zero=>trivial
 | succ d ih=>x1 ⟨ih,ih⟩
lemma IdxTree.get_const {α:Type} (default v:α) (d idx:Nat) :
   (IdxTree.const v d).get default idx=v:=by
 induction d generalizing idx with
 | zero=>rfl
 | succ d ih =>
   s1[IdxTree.const,IdxTree.get];split_ifs <;> x1 ih (idx / 2)
lemma IdxTree.update_hasDepth {α:Type} (f:α->α) {d:Nat} {t:IdxTree α}
   (ht:t.HasDepth d) (idx:Nat):(t.update f idx).HasDepth d:=by
 induction d generalizing t idx with
 | zero =>
   cases t with
   | leaf v=>trivial
   | node _ _=>x1 False.elim ht
 | succ d ih =>
   cases t with
   | leaf _=>x1 False.elim ht
   | node l r =>
     rcases ht with ⟨hl,hr⟩;s1[IdxTree.update];split_ifs
     . x1 ⟨ih hl (idx / 2),hr⟩
     . x1 ⟨hl,ih hr (idx / 2)⟩
lemma IdxTree.get_update {α:Type} (az:α) (f:α->α) {d:Nat} {t:IdxTree α}
   (ht:t.HasDepth d) (idx k:Nat) (bc:idx < 2 ^ d) (hk:k < 2 ^ d) :
   (t.update f idx).get az k=if k=idx then f (t.get az k) else t.get az k:=by
 induction d generalizing t idx k with
 | zero =>
   cases t with
   | leaf v =>
     have hi:idx=0:=by o1
     have bi:k=0:=by o1
     subst hi bi;rfl
   | node _ _=>x1 False.elim ht
 | succ d ih =>
   cases t with
   | leaf _=>x1 False.elim ht
   | node l r =>
     rcases ht with ⟨hl,hr⟩;have bc':idx / 2 < 2 ^ d:=by rw[pow_succ'] at bc;omega
     have hk':k / 2 < 2 ^ d:=by rw[pow_succ'] at hk;omega
     s1[IdxTree.update,IdxTree.get];by_cases hi0:idx % 2=0 <;> by_cases bi:k % 2=0
     . have ab:(idx % 2).beq 0=true:=Nat.beq_eq.mpr hi0
       have ak:(k % 2).beq 0=true:=Nat.beq_eq.mpr bi;s1[ab,ak,↓reduceIte,IdxTree.get];rw[ih hl (idx / 2) (k / 2) bc' hk'];have ax:k / 2=idx / 2 ↔ k=idx:=by o1
       simp[ax]
     . have ab:(idx % 2).beq 0=true:=Nat.beq_eq.mpr hi0
       have ak:(k % 2).beq 0=false:=by cases h:(k % 2).beq 0;rfl;exfalso;x1 bi (Nat.beq_eq.mp h)
       have a0:k ≠ idx:=by o1
       s1[ab,ak,qm,↓reduceIte,IdxTree.get,a0]
     . have ab:(idx % 2).beq 0=false:=by cases h:(idx % 2).beq 0;rfl;exfalso;x1 hi0 (Nat.beq_eq.mp h)
       have ak:(k % 2).beq 0=true:=Nat.beq_eq.mpr bi;have a0:k ≠ idx:=by o1
       s1[ab,ak,qm,↓reduceIte,IdxTree.get,a0]
     . have ab:(idx % 2).beq 0=false:=by cases h:(idx % 2).beq 0;rfl;exfalso;x1 hi0 (Nat.beq_eq.mp h)
       have ak:(k % 2).beq 0=false:=by cases h:(k % 2).beq 0;rfl;exfalso;x1 bi (Nat.beq_eq.mp h)
       s1[ab,ak,qm,↓reduceIte,IdxTree.get];rw[ih hr (idx / 2) (k / 2) bc' hk'];have ax:k / 2=idx / 2 ↔ k=idx:=by o1
       simp[ax]
lemma IdxTree.zipWith_hasDepth {α:Type} (f:α->α->α) {d:Nat}
   {t1 t2:IdxTree α} (h1:t1.HasDepth d) (h2:t2.HasDepth d) :
   (t1.zipWith f t2).HasDepth d:=by
 induction d generalizing t1 t2 with
 | zero =>
   cases t1 <;> cases t2 <;> simp_all [IdxTree.HasDepth,IdxTree.zipWith]
 | succ d ih =>
   cases t1 <;> cases t2 <;> simp_all [IdxTree.HasDepth,IdxTree.zipWith]
lemma IdxTree.get_zipWith {α:Type} (da:α) (f:α->α->α) {d:Nat}
   {t1 t2:IdxTree α} (h1:t1.HasDepth d) (h2:t2.HasDepth d) (k:Nat) :
   (t1.zipWith f t2).get da k=f (t1.get da k) (t2.get da k):=by
 induction d generalizing t1 t2 k with
 | zero =>
   cases t1 <;> cases t2 <;> simp_all [IdxTree.HasDepth,IdxTree.zipWith,IdxTree.get]
 | succ d ih =>
   cases t1 with
   | leaf _=>x1 False.elim h1
   | node l1 r1 =>
     cases t2 with
     | leaf _=>x1 False.elim h2
     | node l2 r2 =>
       rcases h1 with ⟨hl1,hr1⟩;rcases h2 with ⟨hl2,hr2⟩;s1[IdxTree.zipWith,IdxTree.get];split_ifs
       . x1 ih hl1 hl2 (k / 2)
       . x1 ih hr1 hr2 (k / 2)
abbrev bW:=IdxTree c6
def i0 (d:Nat):bW:=IdxTree.const cN d
def o4 (t:bW) (idx:Nat) (v:c6):bW :=
 t.update (fun old=>fM old v) idx
def jJ (t1 t2:bW):bW :=
 t1.zipWith fM t2
def f7 (t:bW) (exp:List bA):Nat->Nat->Bool
 | _,0=>true
 | k,count+1 =>
   let ab:=match exp[k]? with
     | some s=>af s
     | none=>cN
   pC (t.get cN k) ab && f7 t exp (k+1) count
lemma kF {t:bW} {exp:List bA} {start count:Nat}
   (h:f7 t exp start count=true) :
   ∀ k,start<=k->k < start+count ->
     an (t.get cN k) =
       match exp[k]? with | some s=>a6 s | none=>0:=by
 induction count generalizing start with
 | zero=>intro k h1 h2;omega
 | succ c ih =>
   s1[f7,qr] at h;intro k h1 h2;by_cases hk:k=start
   . subst hk
     have ab:=ln h.1;rw[ab];cases hget:exp[k]? with
     | none=>simp[dO]
     | some s=>simp[ck]
   . x1 ih h.2 k (by o1) (by o1)
inductive ChunkTree (α:Type)
 | leaf (xs:List α)
 | br (l r:ChunkTree α)
def ChunkTree.toList {α:Type}:ChunkTree α->List α
 | .leaf xs=>xs
 | .br l r=>l.toList ++ r.toList
end FastArith
section CholeskyDiagDom
def iW (j:Nat):List (Nat × bA)->bA
 | []=>(false,0)
 | (c,s) :: rest=>if c.beq j then s else iW j rest
def eC (Y:IdxTree (List (Nat × bA))) (i j:Nat):bA :=
 if i.ble j then iW j (Y.get [] i)
 else iW i (Y.get [] j)
lemma n9 (Y:IdxTree (List (Nat × bA))) (i j:Nat) :
   eC Y i j=eC Y j i:=by
 unfold eC;by_cases h:i<=j
 . by_cases heq:i=j
   . subst heq;rfl
   . have h1:i.ble j=true:=Nat.ble_eq.mpr h
     have h2:j.ble i=false:=by cases hb:j.ble i;rfl;exfalso;have:=Nat.ble_eq.mp hb;omega
     simp[h1,h2]
 . have h1:i.ble j=false:=by cases hb:i.ble j;rfl;exfalso;x1 h (Nat.ble_eq.mp hb)
   have h2:j.ble i=true:=Nat.ble_eq.mpr (by o1);simp[h1,h2]
def isStrictCol (r:Nat):List (Nat × bA)->Bool
 | []=>true
 | (k,_) :: rest=>k.blt r && isStrictColFrom k r rest
where
 isStrictColFrom (prev r:Nat):List (Nat × bA)->Bool
   | []=>true
   | (k,_) :: rest=>prev.blt k && k.blt r && isStrictColFrom k r rest
lemma gT {prev r:Nat} {l:List (Nat × bA)}
   (h:isStrictCol.isStrictColFrom prev r l=true) :
   ∀ p ∈ l,prev < p.1/\p.1 < r:=by
 induction l generalizing prev with
 | nil=>intro _ hp;cases hp
 | cons hd tl ih =>
   rcases hd with ⟨k,s⟩;s1[isStrictCol.isStrictColFrom,qr,Nat.blt_eq] at h;intro p hp;rcases List.mem_cons.mp hp with rfl | htl
   . x1 ⟨h.1.1,h.1.2⟩
   . have:=ih h.2 p htl
     omega
def aW (k:Nat):List (Nat × bA)->ℝ
 | []=>0
 | (k',s) :: rest=>(if k'=k then a6 s else 0)+aW k rest
lemma cZ {k prev r:Nat} {l:List (Nat × bA)}
   (h:isStrictCol.isStrictColFrom prev r l=true) (hk:k<=prev) :
   aW k l=0:=by
 induction l generalizing prev with
 | nil=>rfl
 | cons hd tl ih =>
   rcases hd with ⟨k',s⟩;s1[isStrictCol.isStrictColFrom,qr,Nat.blt_eq] at h;s1[aW];have ab:k' ≠ k:=by o1
   rw[sl ab,st];x1 ih h.2 (by o1)
def d3 (k1:Nat) (s1:bA) (cont:List (Nat × bA)->c6):List (Nat × bA)->c6
 | []=>cN
 | (k2,s2) :: t2 =>
   if k1.beq k2 then fM (af (ll s1 s2)) (cont t2)
   else if k1.blt k2 then cont ((k2,s2) :: t2)
   else d3 k1 s1 cont t2
def dh:List (Nat × bA)->List (Nat × bA)->c6
 | [],_=>cN
 | (k1,s1) :: t1,ys=>d3 k1 s1 (dh t1) ys
def dg (r:Nat):List (Nat × bA)->Prop
 | []=>True
 | (k,_) :: t=>isStrictCol.isStrictColFrom k r t=true
lemma lw {r:Nat} {c1 c2:List (Nat × bA)}
   (h1:isStrictCol r c1=true) (h2:isStrictCol r c2=true) :
   an (dh c1 c2)=∑ k:Fin r,aW k.val c1*aW k.val c2:=by
 have bi:∀ (l1 l2:List (Nat × bA)),
     (∀ p ∈ l1,p.1 < r)->(∀ p ∈ l2,p.1 < r) ->
     dg r l1->dg r l2 ->
     an (dh l1 l2)=∑ k:Fin r,aW k.val l1*aW k.val l2:=by
   intro l1 l2;induction l1 generalizing l2 with
   | nil =>
     intro _ _ _ _;simp[dh,dO,aW]
   | cons p1 t1 ih1 =>
     rcases p1 with ⟨k1,s1⟩;induction l2 with
     | nil =>
       intro _ _ _ _;simp[dh,d3,dO,aW]
     | cons p2 t2 ih2 =>
       intro az a0 a2 bc;rcases p2 with ⟨k2,s2⟩;have b0:k1 < r:=az (k1,s1) (by simp);have b1:k2 < r:=a0 (k2,s2) (by simp);have bk:∀ p ∈ t1,p.1 < r:=fun p hp=>az p (qH _ hp);have bm:∀ p ∈ t2,p.1 < r:=fun p hp=>a0 p (qH _ hp);have br:dg r t1:=by
         cases t1 with
         | nil=>trivial
         | cons hd tl =>
           rcases hd with ⟨k,s⟩;s1[dg,isStrictCol.isStrictColFrom,qr] at a2 ⊢;x1 a2.2
       have bs:dg r t2:=by
         cases t2 with
         | nil=>trivial
         | cons hd tl =>
           rcases hd with ⟨k,s⟩;s1[dg,isStrictCol.isStrictColFrom,qr] at bc ⊢;x1 bc.2
       s1[dh,d3];by_cases heq:k1=k2
       . subst heq
         have ab:k1.beq k1=true:=Nat.beq_eq.mpr rfl;s1[ab,↓reduceIte,eK,ck,lZ];rw[ih1 t2 bk bm br bs];have ax:∀ k:Fin r,
             aW k.val ((k1,s1) :: t1)*aW k.val ((k1,s2) :: t2) =
             (if k=⟨k1,b0⟩ then a6 s1*a6 s2 else 0) +
             aW k.val t1*aW k.val t2:=by
           intro k;by_cases hk:k=⟨k1,b0⟩
           . subst hk
             s1[aW,↓reduceIte,cZ a2 (le_refl k1),
               cZ bc (le_refl k1),sr,sp]
           . have b2:k1 ≠ k.val:=fun h=>hk (Fin.ext h.symm)
             s1[aW,b2,↓reduceIte,hk,st]
         simp_rw [ax];rw[qn,qL,sk (qk _)]
       . have ab:k1.beq k2=false:=by cases h:k1.beq k2;rfl;exfalso;x1 heq (Nat.beq_eq.mp h)
         by_cases hlt:k1 < k2
         . have ak:k1.blt k2=true:=Nat.blt_eq.mpr hlt
           s1[ab,qm,↓reduceIte,ak];rw[ih1 ((k2,s2) :: t2) bk a0 br bc];a1 qj rfl;intro k _;by_cases hk:k1=k.val
           . subst hk
             have bx:k2 ≠ k.val:=by o1
             have ca:aW k.val t2=0:=cZ bc (by o1);simp[aW,bx,ca]
           . simp[aW,hk]
         . have ak:k1.blt k2=false:=by cases h:k1.blt k2;rfl;exfalso;x1 hlt (Nat.blt_eq.mp h)
           s1[ab,qm,↓reduceIte,ak];rw[show d3 k1 s1 (dh t1) t2=dh ((k1,s1) :: t1) t2 from rfl,
               ih2 az bm a2 bs]
           a1 qj rfl
           intro k _;by_cases hk:k2=k.val
           . subst hk
             have bz:k1 ≠ k.val:=by o1
             have cp:aW k.val t1=0:=cZ a2 (by o1);simp[aW,bz,cp]
           . simp[aW,hk]
 have az:∀ p ∈ c1,p.1 < r:=by
   cases c1 with
   | nil=>intro _ hp;cases hp
   | cons hd tl =>
     rcases hd with ⟨k,s⟩;s1[isStrictCol,qr,Nat.blt_eq] at h1;intro p hp;rcases List.mem_cons.mp hp with rfl | htl
     . x1 h1.1
     . x1 (gT h1.2 p htl).2
 have a0:∀ p ∈ c2,p.1 < r:=by
   cases c2 with
   | nil=>intro _ hp;cases hp
   | cons hd tl =>
     rcases hd with ⟨k,s⟩;s1[isStrictCol,qr,Nat.blt_eq] at h2;intro p hp;rcases List.mem_cons.mp hp with rfl | htl
     . x1 h2.1
     . x1 (gT h2.2 p htl).2
 have a2:dg r c1:=by
   cases c1 with
   | nil=>trivial
   | cons hd tl=>rcases hd with ⟨k,s⟩;s1[isStrictCol,qr] at h1;x1 h1.2
 have bc:dg r c2:=by
   cases c2 with
   | nil=>trivial
   | cons hd tl=>rcases hd with ⟨k,s⟩;s1[isStrictCol,qr] at h2;x1 h2.2
 x1 bi c1 c2 az a0 a2 bc
def dl (Y Rcols:IdxTree (List (Nat × bA))) (S2 lcm i j:Nat):c6 :=
 fM (am S2 (af (eC Y i j)))
  (lm (am lcm (dh (Rcols.get [] i) (Rcols.get [] j))))
def d2 (Y Rcols:IdxTree (List (Nat × bA))) (S2 lcm i:Nat):Nat->Nat->Nat
 | _,0=>0
 | j,cnt+1 =>
   let term:=if j.beq i then 0 else od (dl Y Rcols S2 lcm i j)
   term+d2 Y Rcols S2 lcm i (j+1) cnt
lemma h9 (Y Rcols:IdxTree (List (Nat × bA))) (S2 lcm i start cnt:Nat) :
   (d2 Y Rcols S2 lcm i start cnt:ℝ) =
     ∑ k ∈ Finset.Ico start (start+cnt),
       if k=i then 0 else |an (dl Y Rcols S2 lcm i k)|:=by
 induction cnt generalizing start with
 | zero=>simp[d2]
 | succ c ih =>
   s1[d2,Nat.cast_add];rw[ih (start+1)];have ab:Finset.Ico start (start+(c+1))=insert start (Finset.Ico (start+1) (start+1+c)):=by
     ext x;s1[Finset.mem_Ico,Finset.mem_insert];omega
   rw[ab,Finset.sum_insert (by simp)];congr 1;by_cases hsi:start=i
   . subst hsi;simp
   . have ak:start.beq i=false:=by cases h:start.beq i;rfl;exfalso;x1 hsi (Nat.beq_eq.mp h)
     simp[hsi,ak,nn]
def dj (Y Rcols:IdxTree (List (Nat × bA))) (S2 lcm i:Nat):Nat->Nat->Nat->Nat
 | 0,j,cnt=>d2 Y Rcols S2 lcm i j cnt
 | d+1,j,cnt =>
   let ab:=8*2 ^ d;if cnt.ble ab then
     dj Y Rcols S2 lcm i d j cnt
   else
     dj Y Rcols S2 lcm i d j ab +
     dj Y Rcols S2 lcm i d (j+ab) (cnt - ab)
lemma iz (Y Rcols:IdxTree (List (Nat × bA))) (S2 lcm i d start cnt:Nat) :
   (dj Y Rcols S2 lcm i d start cnt:ℝ) =
     ∑ k ∈ Finset.Ico start (start+cnt),
       if k=i then 0 else |an (dl Y Rcols S2 lcm i k)|:=by
 induction d generalizing start cnt with
 | zero=>x1 h9 Y Rcols S2 lcm i start cnt
 | succ d ih =>
   unfold dj;dsimp only;by_cases hle:cnt<=8*2 ^ d
   . have ab:cnt.ble (8*2 ^ d)=true:=Nat.ble_eq.mpr hle
     s1[ab,↓reduceIte];x1 ih start cnt
   . have ab:cnt.ble (8*2 ^ d)=false:=by
       cases h:cnt.ble (8*2 ^ d);rfl;exfalso;x1 hle (Nat.ble_eq.mp h)
     s1[ab,qm,↓reduceIte,Nat.cast_add];rw[ih start (8*2 ^ d),ih (start+8*2 ^ d) (cnt - 8*2 ^ d)];have h1:start<=start+8*2 ^ d:=Nat.le_add_right _ _;have h2:start+8*2 ^ d<=start+cnt:=by o1
     have h3:start+8*2 ^ d+(cnt - 8*2 ^ d)=start+cnt:=by o1
     rw[h3,Finset.sum_Ico_consecutive _ h1 h2]
lemma jN (Y Rcols:IdxTree (List (Nat × bA))) (S2 lcm i d r:Nat) :
  (dj Y Rcols S2 lcm i d 0 r:ℝ) =
   ∑ j:Fin r,if j.val=i then 0 else |an (dl Y Rcols S2 lcm i j.val)|:=by
 rw[iz,st];symm;rw[qD (fun k=>if k=i then 0 else |an (dl Y Rcols S2 lcm i k)|) r,
   Finset.range_eq_Ico]
def gm (r:Nat) (Y Rcols:IdxTree (List (Nat × bA))) (S2 lcm i:Nat):Bool :=
 isStrictCol r (Rcols.get [] i) &&
 n6 (dl Y Rcols S2 lcm i i) (dj Y Rcols S2 lcm i 4 0 r)
def aD (r:Nat) (Y Rcols:IdxTree (List (Nat × bA))) (S2 lcm:Nat):Nat->Nat->Bool
 | _,0=>true
 | i,cnt+1 =>
   gm r Y Rcols S2 lcm i && aD r Y Rcols S2 lcm (i+1) cnt
lemma ar {r:Nat} {Y Rcols:IdxTree (List (Nat × bA))} {S2 lcm start cnt:Nat}
   (h:aD r Y Rcols S2 lcm start cnt=true) :
   ∀ i,start<=i->i < start+cnt->gm r Y Rcols S2 lcm i=true:=by
 induction cnt generalizing start with
 | zero=>intro i h1 h2;omega
 | succ c ih =>
   s1[aD,qr] at h;intro i h1 h2;by_cases hi:i=start
   . subst hi;x1 h.1
   . x1 ih h.2 i (by o1) (by o1)
theorem bZ {r:Nat} {Y Rcols:IdxTree (List (Nat × bA))} {S lcm:Nat}
   (hS:0 < S)
   (bx:∀ i:Fin r,gm r Y Rcols (S*S) lcm i.val=true) :
   ∀ x:Fin r->ℝ,
     0<=∑ i:Fin r,∑ j:Fin r,x i*a6 (eC Y i.val j.val)*x j:=by
 intro x;have bz:∀ i:Fin r,isStrictCol r (Rcols.get [] i.val)=true:=fun i =>
   (qr _ _ |>.mp (bx i)).1
 have b0:∀ i:Fin r,
     ∑ j:Fin r,(if j=i then 0 else |an (dl Y Rcols (S*S) lcm i.val j.val)|) <=
       an (dl Y Rcols (S*S) lcm i.val i.val):=by
   intro i;have cp:=l5 (qr _ _ |>.mp (bx i)).2;rw[jN] at cp;convert cp using 1
   a1 qj rfl
   intro j _;by_cases hj:j=i
   . subst hj;simp
   . have cs:j.val ≠ i.val:=fun h=>hj (Fin.ext h)
     simp[hj,cs]
 let Δ (i j:Fin r):ℝ:=an (dl Y Rcols (S*S) lcm i.val j.val);have hΔ_eq:∀ i j:Fin r,
     Δ i j=((S*S:Nat):ℝ)*a6 (eC Y i.val j.val) -
             (lcm:ℝ)*∑ k:Fin r,aW k.val (Rcols.get [] i.val)*aW k.val (Rcols.get [] j.val):=by
   intro i j;s1[Δ,dl,eK,eP,ck,jg,
     lw (bz i) (bz j)]
   ring
 have hΔ_symm:∀ i j:Fin r,Δ i j=Δ j i:=by
   intro i j;rw[hΔ_eq,hΔ_eq,n9 Y i.val j.val];congr 2;a1 qj rfl;intro k _;ring
 have hΔ_psd:0<=∑ i:Fin r,∑ j:Fin r,x i*Δ i j*x j:=by
   have h1:∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*(x i) ^ 2 <=
       ∑ i:Fin r,Δ i i*(x i) ^ 2:=by
     a1 rU;intro i _
     rw[← qz];x1 mul_le_mul_of_nonneg_right (b0 i) (sq_nonneg _)
   have h2:∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*((x i) ^ 2 - |x i| * |x j|) =
       (1 / 2:ℝ)*∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*(|x i| - |x j|) ^ 2:=by
     have bm:∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*(x j) ^ 2 =
         ∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*(x i) ^ 2:=by
       rw[qJ];a1 qj rfl;intro i _;a1 qj rfl;intro j _;by_cases h:i=j
       . subst h;simp
       . have h':j ≠ i:=Ne.symm h
         simp[h,h',hΔ_symm i j]
     have b1:∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*(|x i| - |x j|) ^ 2 =
         (∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*(x i) ^ 2) +
         (∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*(x j) ^ 2) -
         2*(∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*(|x i| * |x j|)):=by
       s1[qu,← qn,← rD];a1 qj rfl;intro i _;a1 qj rfl;intro j _;have b2:|x i| ^ 2=(x i) ^ 2:=sq_abs (x i);have ca:|x j| ^ 2=(x j) ^ 2:=sq_abs (x j);have br:(|x i| - |x j|) ^ 2=(x i) ^ 2+(x j) ^ 2 - 2*(|x i| * |x j|):=by
         rw[← b2,← ca];ring
       rw[br];ring
     have ab:∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*((x i) ^ 2 - |x i| * |x j|) =
         (∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*(x i) ^ 2) -
         (∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*(|x i| * |x j|)):=by
       s1[← rD];a1 qj rfl;intro i _;a1 qj rfl;intro j _;ring
     linarith
   have ak:0<=∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*(|x i| - |x j|) ^ 2:=by
     a1 ri;intro i _
     a1 ri;intro j _
     split_ifs
     . simp
     . positivity
   have bk:∑ i:Fin r,∑ j:Fin r,x i*Δ i j*x j =
       (∑ i:Fin r,Δ i i*(x i) ^ 2) +
       (∑ i:Fin r,∑ j:Fin r,if j=i then 0 else x i*Δ i j*x j):=by
     have bs:∀ i:Fin r,∑ j:Fin r,x i*Δ i j*x j =
         Δ i i*(x i) ^ 2+∑ j:Fin r,if j=i then 0 else x i*Δ i j*x j:=by
       intro i;rw[← qs _ _ (qk i)];conv_rhs=>rw[← qs _ _ (qk i)]
       s1[↓reduceIte,st];congr 1
       . ring
       . a1 qj rfl
         intro j hj;rw[sl (Finset.mem_erase.mp hj).1]
     simp_rw [bs,qn]
   have ax:-(∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*(|x i| * |x j|)) <=
       ∑ i:Fin r,∑ j:Fin r,if j=i then 0 else x i*Δ i j*x j:=by
     rw[← rE];a1 rU;intro i _;rw[← rE];a1 rU;intro j _;by_cases hj:j=i
     . simp[hj]
     . s1[hj,↓reduceIte]
       have c0:|x i*Δ i j*x j| = |Δ i j| * (|x i| * |x j|):=by
         rw[abs_mul,abs_mul];ring
       linarith [(abs_le.mp (le_of_eq c0)).1]
   have az:∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*(|x i| * |x j|) <=
       ∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*(x i) ^ 2:=by
     have c1:0<=∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*((x i) ^ 2 - |x i| * |x j|):=by
       rw[h2];positivity
     have ab:∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*((x i) ^ 2 - |x i| * |x j|) =
         (∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*(x i) ^ 2) -
         (∑ i:Fin r,∑ j:Fin r,(if j=i then 0 else |Δ i j|)*(|x i| * |x j|)):=by
       s1[← rD];a1 qj rfl;intro i _;a1 qj rfl;intro j _;ring
     linarith
   linarith
 have a0:((S*S:Nat):ℝ)*(∑ i:Fin r,∑ j:Fin r,x i*a6 (eC Y i.val j.val)*x j) =
     (lcm:ℝ)*(∑ k:Fin r,(∑ i:Fin r,aW k.val (Rcols.get [] i.val)*x i) ^ 2) +
     (∑ i:Fin r,∑ j:Fin r,x i*Δ i j*x j):=by
   have a2:∑ k:Fin r,(∑ i:Fin r,aW k.val (Rcols.get [] i.val)*x i) ^ 2 =
       ∑ i:Fin r,∑ j:Fin r,x i*(∑ k:Fin r,aW k.val (Rcols.get [] i.val)*aW k.val (Rcols.get [] j.val))*x j:=by
     calc ∑ k:Fin r,(∑ i:Fin r,aW k.val (Rcols.get [] i.val)*x i) ^ 2
         = ∑ k:Fin r,∑ i:Fin r,∑ j:Fin r,
             (aW k.val (Rcols.get [] i.val)*x i)*(aW k.val (Rcols.get [] j.val)*x j):=by
           a1 qj rfl;intro k _
           rw[sq,sj]
       _ = ∑ i:Fin r,∑ k:Fin r,∑ j:Fin r,
             (aW k.val (Rcols.get [] i.val)*x i)*(aW k.val (Rcols.get [] j.val)*x j):=qJ
       _ = ∑ i:Fin r,∑ j:Fin r,∑ k:Fin r,
             (aW k.val (Rcols.get [] i.val)*x i)*(aW k.val (Rcols.get [] j.val)*x j):=by
           a1 qj rfl;intro i _;x1 qJ
       _ = _:=by
           a1 qj rfl;intro i _
           a1 qj rfl;intro j _
           rw[qu,qz];a1 qj rfl;intro k _;ring
   rw[a2];simp_rw [hΔ_eq];rw[qu,qu,← qn];a1 qj rfl;intro i _;rw[qu,qu,← qn];a1 qj rfl;intro j _;ring
 have bc:(0:ℝ) < ((S*S:Nat):ℝ):=by p1
 have bi:0<=(lcm:ℝ)*(∑ k:Fin r,(∑ i:Fin r,aW k.val (Rcols.get [] i.val)*x i) ^ 2) +
     (∑ i:Fin r,∑ j:Fin r,x i*Δ i j*x j):=by
   have h1:0<=(lcm:ℝ)*(∑ k:Fin r,(∑ i:Fin r,aW k.val (Rcols.get [] i.val)*x i) ^ 2) :=
     sx (Nat.cast_nonneg lcm) (ri fun _ _=>sq_nonneg _)
   linarith
 nlinarith
def gV (Y:IdxTree (List (Nat × bA))) (a:Nat) (ua:bA):List (Nat × bA)->c6
 | []=>cN
 | (b,ub) :: rest =>
   fM (af (ll (ll ua ub) (eC Y a b))) (gV Y a ua rest)
def iG (Y:IdxTree (List (Nat × bA))) (uj:List (Nat × bA)):List (Nat × bA)->c6
 | []=>cN
 | (a,ua) :: rest =>
   fM (gV Y a ua uj) (iG Y uj rest)
def aj (U Y:IdxTree (List (Nat × bA))) (i j:Nat):c6 :=
 iG Y (U.get [] j) (U.get [] i)
def fg (rr:Nat):List (Nat × bA)->Bool
 | []=>true
 | (a,_) :: rest=>a.blt rr && fg rr rest
def bU (rr:Nat) (U:IdxTree (List (Nat × bA))):Nat->Nat->Bool
 | _,0=>true
 | i,cnt+1=>fg rr (U.get [] i) && bU rr U (i+1) cnt
lemma ja {rr:Nat} {l:List (Nat × bA)} (h:fg rr l=true) :
   ∀ p ∈ l,p.1 < rr:=by
 induction l with
 | nil=>intro _ hp;cases hp
 | cons hd tl ih =>
   rcases hd with ⟨a,s⟩;s1[fg,qr,Nat.blt_eq] at h;intro p hp;rcases List.mem_cons.mp hp with rfl | htl
   . x1 h.1
   . x1 ih h.2 p htl
lemma bF {rr:Nat} {U:IdxTree (List (Nat × bA))} {start cnt:Nat}
   (h:bU rr U start cnt=true) :
   ∀ i,start<=i->i < start+cnt->∀ p ∈ U.get [] i,p.1 < rr:=by
 induction cnt generalizing start with
 | zero=>intro i h1 h2;omega
 | succ c ih =>
   s1[bU,qr] at h;intro i h1 h2;by_cases hi:i=start
   . subst hi;x1 ja h.1
   . x1 ih h.2 i (by o1) (by o1)
lemma lL {rr:Nat} (Y:IdxTree (List (Nat × bA))) (a:Nat) (ua:bA)
   (uj:List (Nat × bA)) (huj:∀ p ∈ uj,p.1 < rr) :
   an (gV Y a ua uj) =
     ∑ b:Fin rr,a6 ua*aW b.val uj*a6 (eC Y a b.val):=by
 induction uj with
 | nil=>simp[gV,dO,aW]
 | cons hd tl ih =>
   rcases hd with ⟨b0,ub0⟩;have ak:b0 < rr:=huj (b0,ub0) (by simp);have ax:∀ p ∈ tl,p.1 < rr:=fun p hp=>huj p (qH _ hp);s1[gV,eK,ck,lZ,ih ax];have ab:∀ b:Fin rr,
       a6 ua*aW b.val ((b0,ub0) :: tl)*a6 (eC Y a b.val) =
       (if b=⟨b0,ak⟩ then a6 ua*a6 ub0*a6 (eC Y a b0) else 0) +
       a6 ua*aW b.val tl*a6 (eC Y a b.val):=by
     intro b;by_cases hb:b=⟨b0,ak⟩
     . subst hb;simp[aW];ring
     . have az:b0 ≠ b.val:=fun h=>hb (Fin.ext h.symm)
       simp[aW,az,hb]
   simp_rw [ab];rw[qn,qL,sk (qk _)]
lemma f1 {rr:Nat} (U Y:IdxTree (List (Nat × bA))) (i j:Nat)
   (hi:∀ p ∈ U.get [] i,p.1 < rr) (hj:∀ p ∈ U.get [] j,p.1 < rr) :
   an (aj U Y i j) =
     ∑ a:Fin rr,∑ b:Fin rr,aW a.val (U.get [] i)*aW b.val (U.get [] j)*a6 (eC Y a.val b.val):=by
 have ak:∀ (ui:List (Nat × bA)),(∀ p ∈ ui,p.1 < rr) ->
     an (iG Y (U.get [] j) ui) =
       ∑ a:Fin rr,∑ b:Fin rr,aW a.val ui*aW b.val (U.get [] j)*a6 (eC Y a.val b.val):=by
   intro ui;induction ui with
   | nil=>intro _;simp[iG,dO,aW]
   | cons hd tl ih =>
     intro bc;rcases hd with ⟨a0,ua0⟩;have ax:a0 < rr:=bc (a0,ua0) (by simp);have az:∀ p ∈ tl,p.1 < rr:=fun p hp=>bc p (qH _ hp);s1[iG,eK,lL Y a0 ua0 (U.get [] j) hj,ih az];have ab:∀ a:Fin rr,
         (∑ b:Fin rr,aW a.val ((a0,ua0) :: tl)*aW b.val (U.get [] j)*a6 (eC Y a.val b.val)) =
         (if a=⟨a0,ax⟩ then ∑ b:Fin rr,a6 ua0*aW b.val (U.get [] j)*a6 (eC Y a0 b.val) else 0) +
         (∑ b:Fin rr,aW a.val tl*aW b.val (U.get [] j)*a6 (eC Y a.val b.val)):=by
       intro a;by_cases ha:a=⟨a0,ax⟩
       . subst ha
         s1[↓reduceIte,aW,← qn];a1 qj rfl;intro b _;ring
       . have a2:a0 ≠ a.val:=fun h=>ha (Fin.ext h.symm)
         s1[ha,↓reduceIte,st,aW,a2,st]
     simp_rw [ab];rw[qn,qL,sk (qk _)]
 x1 ak (U.get [] i) hi
theorem bt {r rr:Nat} (U Y:IdxTree (List (Nat × bA)))
   (hY:∀ x:Fin rr->ℝ,0<=∑ a:Fin rr,∑ b:Fin rr,x a*a6 (eC Y a.val b.val)*x b)
   (hU:∀ i:Fin r,∀ p ∈ U.get [] i.val,p.1 < rr)
   (v:Fin r->ℝ) :
   0<=∑ i:Fin r,∑ j:Fin r,
     if i.val<=j.val then
       (if i=j then (1:ℝ) else 2)*an (aj U Y i.val j.val)*(v i*v j)
     else 0:=by
 have ax:∀ i j:Fin r,an (aj U Y i.val j.val)=an (aj U Y j.val i.val):=by
   intro i j;rw[f1 U Y i.val j.val (hU i) (hU j),f1 U Y j.val i.val (hU j) (hU i),qJ];a1 qj rfl;intro a _;a1 qj rfl;intro b _;rw[n9 Y a.val b.val];ring
 have az:∑ i:Fin r,∑ j:Fin r,
     (if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj U Y i.val j.val)*(v i*v j) else 0) =
     ∑ i:Fin r,∑ j:Fin r,an (aj U Y i.val j.val)*(v i*v j):=by
   have ab:∑ i:Fin r,∑ j:Fin r,an (aj U Y i.val j.val)*(v i*v j) =
       (∑ i:Fin r,∑ j:Fin r,if i.val<=j.val then an (aj U Y i.val j.val)*(v i*v j) else 0) +
       (∑ i:Fin r,∑ j:Fin r,if j.val < i.val then an (aj U Y i.val j.val)*(v i*v j) else 0):=by
     s1[← qn];a1 qj rfl;intro i _;a1 qj rfl;intro j _;by_cases h:i.val<=j.val
     . have hn:¬(j.val < i.val):=by o1
       simp[h,hn]
     . have hl:j.val < i.val:=by o1
       simp[h,hl]
   have a2:∑ i:Fin r,∑ j:Fin r,(if j.val < i.val then an (aj U Y i.val j.val)*(v i*v j) else 0) =
       ∑ i:Fin r,∑ j:Fin r,(if i.val < j.val then an (aj U Y i.val j.val)*(v i*v j) else 0):=by
     rw[qJ];a1 qj rfl;intro i _;a1 qj rfl;intro j _;by_cases h:i.val < j.val
     . s1[h,↓reduceIte,ax j i];ring
     . simp[h]
   rw[ab,a2];s1[← qn];a1 qj rfl;intro i _;a1 qj rfl;intro j _;by_cases hle:i.val<=j.val
   . by_cases heq:i=j
     . subst heq;simp
     . have bc:i.val < j.val:=Nat.lt_of_le_of_ne hle (fun h=>heq (Fin.ext h))
       s1[hle,heq,bc,↓reduceIte];ring
   . have bi:¬(i.val < j.val):=by o1
     simp[hle,bi]
 rw[az];let x:Fin rr->ℝ:=fun a=>∑ i:Fin r,v i*aW a.val (U.get [] i.val);have a0:∑ i:Fin r,∑ j:Fin r,an (aj U Y i.val j.val)*(v i*v j) =
     ∑ a:Fin rr,∑ b:Fin rr,x a*a6 (eC Y a.val b.val)*x b:=by
   calc ∑ i:Fin r,∑ j:Fin r,an (aj U Y i.val j.val)*(v i*v j)
       = ∑ i:Fin r,∑ j:Fin r,
           (∑ a:Fin rr,∑ b:Fin rr,aW a.val (U.get [] i.val)*aW b.val (U.get [] j.val)*a6 (eC Y a.val b.val))*(v i*v j):=by
         a1 qj rfl;intro i _
         a1 qj rfl;intro j _
         rw[f1 U Y i.val j.val (hU i) (hU j)]
     _ = ∑ a:Fin rr,∑ b:Fin rr,
           ∑ i:Fin r,∑ j:Fin r,
             (v i*aW a.val (U.get [] i.val))*(v j*aW b.val (U.get [] j.val))*a6 (eC Y a.val b.val):=by
         simp_rw [qz];have ak:∀ i:Fin r,
             ∑ j:Fin r,∑ a:Fin rr,∑ b:Fin rr,
               aW a.val (U.get [] i.val)*aW b.val (U.get [] j.val)*a6 (eC Y a.val b.val)*(v i*v j) =
             ∑ a:Fin rr,∑ b:Fin rr,∑ j:Fin r,
               aW a.val (U.get [] i.val)*aW b.val (U.get [] j.val)*a6 (eC Y a.val b.val)*(v i*v j):=by
           intro i;rw[qJ];a1 qj rfl;intro a _;x1 qJ
         simp_rw [ak];rw[qJ];a1 qj rfl;intro a _;rw[qJ];a1 qj rfl;intro b _;a1 qj rfl;intro i _;a1 qj rfl;intro j _;ring
     _ = ∑ a:Fin rr,∑ b:Fin rr,x a*a6 (eC Y a.val b.val)*x b:=by
         a1 qj rfl;intro a _
         a1 qj rfl;intro b _
         s1[x,qz,qu];rw[qJ];a1 qj rfl;intro i _;a1 qj rfl;intro j _;ring
 rw[a0];x1 hY x
end CholeskyDiagDom
section TraceInvariance
lemma bG (n a b:Nat):ad n a b=ad n b a:=by
 rw[bw,bw];congr 1;congr 1;a1 qj rfl;intro k _;set x:=(ai n a k.val).val;set y:=(ai n b k.val).val;have hx:x < 4:=(ai n a k.val).isLt;have hy:y < 4:=(ai n b k.val).isLt;interval_cases x <;> interval_cases y <;> decide
def cB (n:Nat) (y:Fin (4 ^ n)->ℝ):Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
 ∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),(y a:ℂ) • ae n a.val
def aG (n:Nat) (y:Fin (4 ^ n)->ℝ):Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
 ∑ a:Fin (4 ^ n),if a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false then (y a:ℂ) • ae n a.val else 0
def bo (n:Nat) (y:Fin (4 ^ n)->ℝ):Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
 ∑ a:Fin (4 ^ n),if ad n 1 a.val=true then (y a:ℂ) • ae n a.val else 0
def cl {n:Nat} (σ:b9 n):Fin (4 ^ n) ≃ Fin (4 ^ n) where
 toFun a:=(σ.val (a,false)).1
 invFun b:=(σ⁻¹.val (b,false)).1
 left_inv a:=by
   dsimp only;have ab:σ⁻¹.val=σ.val.symm:=rfl;set p:=σ.val (a,false) with hp;cases hb:p.2
   . have h1:(p.1,false)=p:=Prod.ext rfl hb.symm
     rw[ab,h1,hp,rI]
   . have h1:(p.1,false)=cf p:=by rw[cf];ext <;> simp[hb]
     rw[h1,σ⁻¹.2.2 p,ab,hp,rI];rfl
 right_inv b:=by
   dsimp only;have ab:σ⁻¹.val=σ.val.symm:=rfl;set p:=σ⁻¹.val (b,false) with hp;cases hb:p.2
   . have h1:(p.1,false)=p:=Prod.ext rfl hb.symm
     rw[h1,hp,ab,qC]
   . have h1:(p.1,false)=cf p:=by rw[cf];ext <;> simp[hb]
     rw[h1,σ.2.2 p,hp,ab,qC];rfl
lemma eJ {n:Nat} (σ:b9 n) :
  cl σ ⟨0,by p1⟩=⟨0,by p1⟩:=by
 change (σ.val (⟨0,by p1⟩,false)).1=⟨0,by p1⟩;have h:=σ.2.1 false;x1 sm Prod.fst h
lemma c8 {d:Nat} {U A B A' B':Matrix (Fin d) (Fin d) ℂ}
   (hU:Uᴴ*U=1) (hA:U*A*Uᴴ=A') (hB:U*B*Uᴴ=B') :
   U*(A*B)*Uᴴ=A'*B':=by
 rw[← hA,← hB]
 calc U*(A*B)*Uᴴ=U*A*(1*B)*Uᴴ:=by simp[Matrix.mul_assoc]
   _ = U*A*(Uᴴ*U*B)*Uᴴ:=by rw[hU]
   _ = (U*A*Uᴴ)*(U*B*Uᴴ):=by simp[Matrix.mul_assoc]
lemma di {d:Nat} {U A B:Matrix (Fin d) (Fin d) ℂ}
  (hU:Uᴴ*U=1) (h:U*A*Uᴴ=B):A.trace=B.trace:=by
 rw[← h,Matrix.trace_mul_cycle,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hU,qy]
lemma gQ {n:Nat} {U:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {σ:b9 n}
   (hU:bV U σ) (y:Fin (4 ^ n)->ℝ) :
   U*cB n (as σ y)*Uᴴ=cB n y:=by
 unfold cB;rw[qO,qN];let e:=cl σ;have h0:e ⟨0,by p1⟩=⟨0,by p1⟩:=eJ σ;have ab:∀ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),
     e a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)):=by
   intro a ha;rw[Finset.mem_erase] at ha ⊢;x1 ⟨fun h=>ha.1 (e.injective (h.trans h0.symm)),qk _⟩
 e1 rH (fun a _=>e a) ab (fun a₁ _ a₂ _ h=>e.injective h) ?_ ?_
 . intro b hb
   e1 ⟨e.symm b,?_,e.apply_symm_apply b⟩
   rw[Finset.mem_erase] at hb ⊢;e1 ⟨fun h=>hb.1 ?_,qk _⟩;have:=sm e h;rw[e.apply_symm_apply,h0] at this;x1 this
 . intro a _
   rw[qo,ql,hU.2.2 a];s1[as,e,cl,Equiv.coe_fn_mk];cases (σ.val (a,false)).2 <;> simp
lemma cA {n:Nat} (h1:1 < 4 ^ n) (v:Fin (4 ^ n)) (hv:ad n 1 v.val=false) :
  (ba n v).val (⟨1,h1⟩,false)=(⟨1,h1⟩,false):=by
 have ab:ad n v.val 1=false:=by rw[bG];x1 hv
 ext <;> simp[ba,c3,aM,ab]
lemma dn {n:Nat} (h1:1 < 4 ^ n)
   {U:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {σ:b9 n}
   (hU:bV U σ) (az:σ.val (⟨1,h1⟩,false)=(⟨1,h1⟩,false)) (a:Fin (4 ^ n)) :
   ad n 1 (σ.val (a,false)).1.val=ad n 1 a.val:=by
 have a0:U*ae n 1*Uᴴ=ae n 1:=by
   have:=hU.2.2 ⟨1,h1⟩;simp[az] at this;x1 this
 have a2:=hU.2.2 a;set p:=σ.val (a,false) with hp;set s:ℂ:=if p.2 then -1 else 1
 have ax:s ≠ 0:=by dsimp [s];cases p.2 <;> norm_num
 have ak:U*(ae n 1*ae n a.val)*Uᴴ=s • (ae n 1*ae n p.1.val):=by
   rw[c8 hU.2.1 a0 a2,qo]
 have ab:U*(ae n a.val*ae n 1)*Uᴴ=s • (ae n p.1.val*ae n 1):=by
   rw[c8 hU.2.1 a2 a0,ql]
 have bc:=bN n 1 a.val;have bi:=bN n 1 p.1.val;rw[bc,qo,ql,ab,smul_comm,bi] at ak;have bk:=sm (fun M=>(M*(ae n p.1.val*ae n 1)).trace) ak;have bm:ae n p.1.val*ae n 1*(ae n p.1.val*ae n 1) =
     (if ad n 1 p.1.val then (-1:ℂ) else 1) • 1:=by
   calc ae n p.1.val*ae n 1*(ae n p.1.val*ae n 1)
       = ae n p.1.val*(ae n 1*ae n p.1.val)*ae n 1:=by simp[Matrix.mul_assoc]
     _ = ae n p.1.val*((if ad n 1 p.1.val then (-1:ℂ) else 1) • (ae n p.1.val*ae n 1))*ae n 1:=by
         rw[bi]
     _ = (if ad n 1 p.1.val then (-1:ℂ) else 1) • (ae n p.1.val*ae n p.1.val*(ae n 1*ae n 1)):=by
         rw[qo,ql];simp[Matrix.mul_assoc]
     _ = (if ad n 1 p.1.val then (-1:ℂ) else 1) • 1:=by rw[b8,b8,qy]
 s1[ql,bm,Matrix.trace_smul,qR,
   smul_eq_mul,Fintype.card_fin,rh,qS] at bk
 have br:(2 ^ n:ℂ) ≠ 0:=pow_ne_zero n (by n1);cases hA:ad n 1 a.val <;> cases hP:ad n 1 p.1.val
 . rfl
 . s1[hA,hP,qm,↓reduceIte,sv,neg_mul] at bk
   have h0:(2:ℂ)*(s*(2 ^ n:ℂ))=0:=by linear_combination -bk
   x1 absurd ((mul_eq_zero.mp h0).resolve_left (by n1)) (mul_ne_zero ax br)
 . s1[hA,hP,qm,↓reduceIte,sv,neg_mul] at bk
   have h0:(2:ℂ)*(s*(2 ^ n:ℂ))=0:=by linear_combination -bk
   x1 absurd ((mul_eq_zero.mp h0).resolve_left (by n1)) (mul_ne_zero ax br)
 . rfl
lemma bY {n:Nat} (h1:1 < 4 ^ n)
   {U:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {σ:b9 n}
   (hU:bV U σ) (a0:σ.val (⟨1,h1⟩,false)=(⟨1,h1⟩,false)) (y:Fin (4 ^ n)->ℝ) :
   U*aG n (as σ y)*Uᴴ=aG n y:=by
 unfold aG;rw[qO,qN];let e:=cl σ;have a2:e ⟨0,by p1⟩=⟨0,by p1⟩:=eJ σ;have bc:e ⟨1,h1⟩=⟨1,h1⟩:=sm Prod.fst a0;e1 Fintype.sum_equiv e _ _ fun a=>?_;have ak:(a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false) ↔
     ((e a).val ≠ 0/\(e a).val ≠ 1/\ad n 1 (e a).val=false):=by
   have ax:a.val ≠ 0 ↔ (e a).val ≠ 0:=by
     constructor <;> intro h h0
     . x1 h (sm Fin.val (e.injective (Fin.ext h0 |>.trans a2.symm)))
     . x1 h (by rw[show a=⟨0,by p1⟩ from Fin.ext h0,a2])
   have az:a.val ≠ 1 ↔ (e a).val ≠ 1:=by
     constructor <;> intro h h1'
     . x1 h (sm Fin.val (e.injective (Fin.ext h1' |>.trans bc.symm)))
     . x1 h (by rw[show a=⟨1,h1⟩ from Fin.ext h1',bc])
   have hs:ad n 1 (e a).val=ad n 1 a.val:=dn h1 hU a0 a;rw[ax,az,hs]
 by_cases hc:a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false
 . have hc':=ak.mp hc
   rw[sk hc,sk hc',qo,ql,hU.2.2 a];s1[as,e,cl,Equiv.coe_fn_mk];cases (σ.val (a,false)).2 <;> simp
 . have hc':¬((e a).val ≠ 0/\(e a).val ≠ 1/\ad n 1 (e a).val=false):=fun h=>hc (ak.mpr h)
   rw[sl hc,sl hc'];simp
lemma dw {n:Nat} (h1:1 < 4 ^ n)
   {U:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {σ:b9 n}
   (hU:bV U σ) (ak:σ.val (⟨1,h1⟩,false)=(⟨1,h1⟩,false)) (y:Fin (4 ^ n)->ℝ) :
   U*bo n (as σ y)*Uᴴ=bo n y:=by
 unfold bo;rw[qO,qN];let e:=cl σ;e1 Fintype.sum_equiv e _ _ fun a=>?_;have hs:ad n 1 (e a).val=ad n 1 a.val:=dn h1 hU ak a;by_cases hc:ad n 1 a.val=true
 . have hc':ad n 1 (e a).val=true:=hs.trans hc
   rw[sk hc,sk hc',qo,ql,hU.2.2 a];s1[as,e,cl,Equiv.coe_fn_mk];cases (σ.val (a,false)).2 <;> simp
 . have hc':¬(ad n 1 (e a).val=true):=by rwa [hs]
   rw[sl hc,sl hc'];simp
lemma oe (e:Nat) :
  (b6 e).re=if e % 4=0 then 1 else if e % 4=2 then -1 else 0:=by
 unfold b6;have hm:=qp e (by d1:0 < 4);interval_cases (e % 4) <;> simp
lemma bE (n a b:Nat) (hs:ad n a b=false) :
   ah n a b % 4=0 ∨ ah n a b % 4=2:=by
 have hc:=bN n a b;s1[hs,qm,↓reduceIte,sD] at hc;have ab:(ae n a*ae n b)ᴴ=ae n a*ae n b:=by
   rw[qG,(bO n a).eq,(bO n b).eq,← hc]
 rw[b3,qP,(bO n (a ^^^ b)).eq] at ab;have ak:=sm (fun M=>(M*ae n (a ^^^ b)).trace) ab;s1[ql,Matrix.trace_smul,smul_eq_mul,b8,qR,
   Fintype.card_fin,rh,qS] at ak
 have ax:(2 ^ n:ℂ) ≠ 0:=pow_ne_zero n (by n1);have az:star (b6 (ah n a b))=b6 (ah n a b) :=
   mul_right_cancel₀ ax ak
 unfold b6 at az;have hm:=qp (ah n a b) (by d1:0 < 4);interval_cases (ah n a b % 4)
 . left;rfl
 . exfalso;simp at az;have:=sm Complex.im az;norm_num at this
 . right;rfl
 . exfalso;simp at az;have:=sm Complex.im az;norm_num at this
lemma cP (n a b:Nat) (hs:ad n a b=true) :
   ah n a b % 4=1 ∨ ah n a b % 4=3:=by
 have hc:=bN n a b;s1[hs,↓reduceIte,neg_smul,sD] at hc;have ab:(ae n a*ae n b)ᴴ=-(ae n a*ae n b):=by
   rw[qG,(bO n a).eq,(bO n b).eq];have:=sm Neg.neg hc;simpa using this.symm
 rw[b3,qP,(bO n (a ^^^ b)).eq] at ab;have ak:=sm (fun M=>(M*ae n (a ^^^ b)).trace) ab;s1[ql,rl,rx,Matrix.trace_smul,smul_eq_mul,
   b8,qR,Fintype.card_fin,rh,qS] at ak
 have ax:(2 ^ n:ℂ) ≠ 0:=pow_ne_zero n (by n1);have az:star (b6 (ah n a b))=-b6 (ah n a b) :=
   mul_right_cancel₀ ax (by simpa [neg_mul] using ak)
 unfold b6 at az;have hm:=qp (ah n a b) (by d1:0 < 4);interval_cases (ah n a b % 4)
 . exfalso;simp at az;norm_num at az
 . left;rfl
 . exfalso;simp at az;norm_num at az
 . right;rfl
lemma fL (n:Nat) (a b:Fin (4 ^ n)) :
  (ae n a.val*ae n b.val).trace=if a=b then (2 ^ n:ℂ) else 0 :=
 dx a b
lemma fK (n:Nat) (a b c:Fin (4 ^ n)) :
   (ae n a.val*ae n b.val*ae n c.val).trace =
     if c.val=a.val ^^^ b.val then b6 (ah n a.val b.val)*(2 ^ n:ℂ) else 0:=by
 rw[b3,ql,Matrix.trace_smul,smul_eq_mul];let ab:Fin (4 ^ n):=⟨a.val ^^^ b.val,ay a.isLt b.isLt⟩;change b6 (ah n a.val b.val)*(ae n ab.val*ae n c.val).trace=_;rw[dx ab c];by_cases h:c.val=a.val ^^^ b.val
 . have ak:ab=c:=Fin.ext h.symm
   simp[h,ak]
 . have ak:ab ≠ c:=fun hh=>h (sm Fin.val hh).symm
   simp[h,ak]
lemma jc (n:Nat) (a b c d:Fin (4 ^ n)) :
   (ae n a.val*ae n b.val*ae n c.val*ae n d.val).trace =
     if d.val=a.val ^^^ b.val ^^^ c.val then
       b6 (ah n a.val b.val+ah n (a.val ^^^ b.val) c.val)*(2 ^ n:ℂ)
     else 0:=by
 rw[b3 n a.val b.val,ql,ql,Matrix.trace_smul,smul_eq_mul];let ab:Fin (4 ^ n):=⟨a.val ^^^ b.val,ay a.isLt b.isLt⟩;change b6 (ah n a.val b.val)*(ae n ab.val*ae n c.val*ae n d.val).trace=_;rw[fK n ab c d];by_cases h:d.val=a.val ^^^ b.val ^^^ c.val
 . s1[ab,h,↓reduceIte,← mul_assoc,← e7]
 . simp[ab,h]
lemma jf (n:Nat) (y:Fin (4 ^ n)->ℝ) :
   ((aG n y*aG n y).trace).re / (2 ^ n:ℝ) =
     ∑ a:Fin (4 ^ n),if a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false then (y a) ^ 2 else 0:=by
 unfold aG;rw[qN,qB];simp_rw [qO,qB];have ab:∀ a:Fin (4 ^ n),
     (∑ b:Fin (4 ^ n),
       ((if a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false then (y a:ℂ) • ae n a.val else 0) *
        (if b.val ≠ 0/\b.val ≠ 1/\ad n 1 b.val=false then (y b:ℂ) • ae n b.val else 0)).trace) =
     ((if a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false then (y a) ^ 2*(2 ^ n:ℝ) else 0:ℝ):ℂ):=by
   intro a;by_cases ha:a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false
   . rw[sk ha]
     have ak:∀ b:Fin (4 ^ n),
         ((y a:ℂ) • ae n a.val *
           if b.val ≠ 0/\b.val ≠ 1/\ad n 1 b.val=false then (y b:ℂ) • ae n b.val else 0).trace =
         if b=a then (((y a) ^ 2*(2 ^ n:ℝ):ℝ):ℂ) else 0:=by
       intro b;by_cases hba:b=a
       . subst hba
         rw[sk ha,sk rfl,ql,qo,Matrix.trace_smul,Matrix.trace_smul,
             fL,sk rfl]
         s1[smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat];ring
       . rw[sl hba]
         by_cases hb:b.val ≠ 0/\b.val ≠ 1/\ad n 1 b.val=false
         . rw[sk hb,ql,qo,Matrix.trace_smul,Matrix.trace_smul,
               fL,sl (Ne.symm hba)];simp
         . rw[sl hb];simp
     simp_rw [ak];rw[qL,sk (qk a),sk ha]
   . rw[sl ha,sl ha,sf]
     a1 qE;intro b _;simp
 simp_rw [ab];rw[← rQ,rY];have ax:(∑ a:Fin (4 ^ n),if a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false then (y a) ^ 2*(2 ^ n:ℝ) else 0) =
     (∑ a:Fin (4 ^ n),if a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false then (y a) ^ 2 else 0)*(2 ^ n:ℝ):=by
   rw[qz];a1 qj rfl;intro a _;split_ifs <;> ring
 rw[ax,mul_div_cancel_right₀ _ (by p1)]
lemma o6 (n:Nat) (y:Fin (4 ^ n)->ℝ) :
   ((bo n y*bo n y).trace).re / (2 ^ n:ℝ) =
     ∑ a:Fin (4 ^ n),if ad n 1 a.val=true then (y a) ^ 2 else 0:=by
 unfold bo;rw[qN,qB];simp_rw [qO,qB];have ab:∀ a:Fin (4 ^ n),
     (∑ b:Fin (4 ^ n),
       ((if ad n 1 a.val=true then (y a:ℂ) • ae n a.val else 0) *
        (if ad n 1 b.val=true then (y b:ℂ) • ae n b.val else 0)).trace) =
     ((if ad n 1 a.val=true then (y a) ^ 2*(2 ^ n:ℝ) else 0:ℝ):ℂ):=by
   intro a;by_cases ha:ad n 1 a.val=true
   . rw[sk ha]
     have ak:∀ b:Fin (4 ^ n),
         ((y a:ℂ) • ae n a.val *
           if ad n 1 b.val=true then (y b:ℂ) • ae n b.val else 0).trace =
         if b=a then (((y a) ^ 2*(2 ^ n:ℝ):ℝ):ℂ) else 0:=by
       intro b;by_cases hba:b=a
       . subst hba
         rw[sk ha,sk rfl,ql,qo,Matrix.trace_smul,Matrix.trace_smul,
             fL,sk rfl]
         s1[smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat];ring
       . rw[sl hba]
         by_cases hb:ad n 1 b.val=true
         . rw[sk hb,ql,qo,Matrix.trace_smul,Matrix.trace_smul,
               fL,sl (Ne.symm hba)];simp
         . rw[sl hb];simp
     simp_rw [ak];rw[qL,sk (qk a),sk ha]
   . rw[sl ha,sl ha,sf]
     a1 qE;intro b _;simp
 simp_rw [ab];rw[← rQ,rY];have ax:(∑ a:Fin (4 ^ n),if ad n 1 a.val=true then (y a) ^ 2*(2 ^ n:ℝ) else 0) =
     (∑ a:Fin (4 ^ n),if ad n 1 a.val=true then (y a) ^ 2 else 0)*(2 ^ n:ℝ):=by
   rw[qz];a1 qj rfl;intro a _;split_ifs <;> ring
 rw[ax,mul_div_cancel_right₀ _ (by p1)]
def dP (n:Nat) (h1:1 < 4 ^ n) (y:Fin (4 ^ n)->ℝ):ℝ :=
 ∑ a:Fin (4 ^ n),
  if 2<=a.val/\a.val < (a.val ^^^ 1)/\ad n 1 a.val=false then
   (if ah n a.val (a.val ^^^ 1) % 4=0 then (1:ℝ) else -1) *
    y a*y ⟨a.val ^^^ 1,ay a.isLt h1⟩
  else 0
lemma eE (n a:Nat) (ha:ad n 1 a=false) :
  ad n a (a ^^^ 1)=false:=by
 rw[qI a 1,bX,bG];x1 ha
lemma cI (n a b:Nat) (hs:ad n a b=false) :
  ah n a b % 4=ah n b a % 4:=by
 have hc:=bN n a b;s1[hs,qm,↓reduceIte,sD] at hc;rw[b3,b3,qI b a] at hc;have ab:=sm (fun M=>(M*ae n (a ^^^ b)).trace) hc;s1[ql,Matrix.trace_smul,smul_eq_mul,b8,qR,
  Fintype.card_fin,rh,qS] at ab
 have ak:(2 ^ n:ℂ) ≠ 0:=pow_ne_zero n (by n1);have ax:b6 (ah n a b)=b6 (ah n b a):=mul_right_cancel₀ ak ab;unfold b6 at ax;have h1:=qp (ah n a b) (by d1:0 < 4);have h2:=qp (ah n b a) (by d1:0 < 4);interval_cases hA:(ah n a b % 4) <;> interval_cases hB:(ah n b a % 4) <;>
  first | rfl | (exfalso;simp_all;try norm_num at ax;try (have:=sm Complex.im ax;norm_num at this))
lemma fB (n a b:Nat) (hs:ad n a b=false) :
   ah n a (a ^^^ b) % 4=ah n a b % 4:=by
 have ak:ae n a*(ae n a*ae n b)=ae n b:=by
   rw[← Matrix.mul_assoc,b8,qy]
 rw[b3 n a b,qo,b3 n a (a ^^^ b),smul_smul,← e7] at ak;have hx:a ^^^ (a ^^^ b)=b:=by rw[← qK,qM,rc]
 rw[hx] at ak;have ax:=sm (fun M=>(M*ae n b).trace) ak;s1[ql,Matrix.trace_smul,smul_eq_mul,b8,qR,
   Fintype.card_fin,rh,qS] at ax
 have az:(2 ^ n:ℂ) ≠ 0:=pow_ne_zero n (by n1);have a0:b6 (ah n a b+ah n a (a ^^^ b))=1:=mul_right_cancel₀ az (by simpa using ax);have ab:(ah n a b+ah n a (a ^^^ b)) % 4=0:=by
   unfold b6 at a0;have hm:=qp (ah n a b+ah n a (a ^^^ b)) (by d1:0 < 4);interval_cases ((ah n a b+ah n a (a ^^^ b)) % 4)
   . rfl
   . exfalso;have:=sm Complex.re a0;norm_num at this
   . exfalso;have:=sm Complex.re a0;norm_num at this
   . exfalso;have:=sm Complex.re a0;norm_num at this
 rcases bE n a b hs with h0 | h2 <;> omega
lemma je {n:Nat} (h1:1 < 4 ^ n) (y:Fin (4 ^ n)->ℝ) :
   ((ae n 1*aG n y*aG n y).trace).re / (2*(2 ^ n:ℝ)) =
     dP n h1 y:=by
 have a2:((ae n 1*aG n y*aG n y).trace).re / (2 ^ n:ℝ) =
     ∑ a:Fin (4 ^ n),
       if a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false then
         (if ah n a.val (a.val ^^^ 1) % 4=0 then (1:ℝ) else -1) *
           y a*y ⟨a.val ^^^ 1,ay a.isLt h1⟩
       else 0:=by
   have b1:(ae n 1*aG n y*aG n y).trace =
       ∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),
         ((ae n 1*(if a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false then (y a:ℂ) • ae n a.val else 0)) *
          (if b.val ≠ 0/\b.val ≠ 1/\ad n 1 b.val=false then (y b:ℂ) • ae n b.val else 0)).trace:=by
     unfold aG;have c2:ae n 1*∑ a:Fin (4 ^ n),(if a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false then (y a:ℂ) • ae n a.val else 0) =
         ∑ a:Fin (4 ^ n),ae n 1*(if a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false then (y a:ℂ) • ae n a.val else 0) :=
       qO _ _ _
     rw[c2,qN,qB];a1 qj rfl;intro a _;rw[qO,qB]
   rw[b1];have bc:∀ a:Fin (4 ^ n),
       (∑ b:Fin (4 ^ n),
         ((ae n 1*if a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false then (y a:ℂ) • ae n a.val else 0) *
          (if b.val ≠ 0/\b.val ≠ 1/\ad n 1 b.val=false then (y b:ℂ) • ae n b.val else 0)).trace) =
       ((if a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false then
           (if ah n a.val (a.val ^^^ 1) % 4=0 then (1:ℝ) else -1) *
             y a*y ⟨a.val ^^^ 1,ay a.isLt h1⟩*(2 ^ n:ℝ)
         else 0:ℝ):ℂ):=by
     intro a;by_cases ha:a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false
     . rw[sk ha]
       let b0:Fin (4 ^ n):=⟨a.val ^^^ 1,ay a.isLt h1⟩;have ax:b0.val ≠ 0/\b0.val ≠ 1/\ad n 1 b0.val=false:=by
         e1 ⟨?_,?_,?_⟩
         . intro h0;a1 ha.2.1
           have h0':a.val ^^^ 1=0:=h0;have:=sm (· ^^^ 1) h0';simp at this;x1 this
         . intro h1';a1 ha.1
           have h1'':a.val ^^^ 1=1:=h1';have:=sm (· ^^^ 1) h1'';simp at this;x1 sm Fin.val this
         . change ad n 1 (a.val ^^^ 1)=false
           rw[bX];x1 ha.2.2
       have br:∀ b:Fin (4 ^ n),
           (ae n 1*((y a:ℂ) • ae n a.val) *
             if b.val ≠ 0/\b.val ≠ 1/\ad n 1 b.val=false then (y b:ℂ) • ae n b.val else 0).trace =
           if b=b0 then
             (((if ah n a.val (a.val ^^^ 1) % 4=0 then (1:ℝ) else -1)*y a*y b0*(2 ^ n:ℝ):ℝ):ℂ)
           else 0:=by
         intro b;by_cases hbb:b=b0
         . subst hbb
           rw[sk ax,sk rfl];s1[qo,ql,Matrix.trace_smul,smul_eq_mul];have az:=fK n ⟨1,h1⟩ a b0;have ca:b0.val=1 ^^^ a.val:=qI a.val 1;rw[sk ca] at az;rw[az];have bs:ah n 1 a.val % 4=ah n a.val (a.val ^^^ 1) % 4:=by
             rw[← cI n a.val 1 (by rw[bG];x1 ha.2.2)];x1 (fB n a.val 1 (by rw[bG];x1 ha.2.2)).symm
           have a0:ad n a.val (a.val ^^^ 1)=false:=eE n a.val ha.2.2;have hi:b6 (ah n 1 a.val)=((if ah n a.val (a.val ^^^ 1) % 4=0 then (1:ℝ) else -1:ℝ):ℂ):=by
             unfold b6;rw[bs];rcases bE n a.val (a.val ^^^ 1) a0 with h0 | h2
             . simp[h0]
             . simp[h2]
           rw[hi];push_cast;ring
         . rw[sl hbb]
           by_cases hb:b.val ≠ 0/\b.val ≠ 1/\ad n 1 b.val=false
           . rw[sk hb]
             s1[qo,ql,Matrix.trace_smul,smul_eq_mul];have az:=fK n ⟨1,h1⟩ a b;have db:b.val ≠ 1 ^^^ a.val:=fun h=>hbb (Fin.ext (h.trans (qI 1 a.val)));rw[sl db] at az;simp[az]
           . rw[sl hb];simp
       simp_rw [br];rw[qL,sk (qk b0),sk ha]
     . rw[sl ha,sl ha,sf]
       a1 qE;intro b _;simp
   simp_rw [bc];rw[← rQ,rY];have cp:(∑ a:Fin (4 ^ n),
       if a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false then
         (if ah n a.val (a.val ^^^ 1) % 4=0 then (1:ℝ) else -1) *
           y a*y ⟨a.val ^^^ 1,ay a.isLt h1⟩*(2 ^ n:ℝ)
       else 0) =
       (∑ a:Fin (4 ^ n),
         if a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false then
           (if ah n a.val (a.val ^^^ 1) % 4=0 then (1:ℝ) else -1) *
             y a*y ⟨a.val ^^^ 1,ay a.isLt h1⟩
         else 0)*(2 ^ n:ℝ):=by
     rw[qz];a1 qj rfl;intro a _;split_ifs <;> ring
   rw[cp,mul_div_cancel_right₀ _ (by p1)]
 have cs:(∑ a:Fin (4 ^ n),
     if a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false then
       (if ah n a.val (a.val ^^^ 1) % 4=0 then (1:ℝ) else -1) *
         y a*y ⟨a.val ^^^ 1,ay a.isLt h1⟩
     else 0)=2*dP n h1 y:=by
   let c0:Fin (4 ^ n) ≃ Fin (4 ^ n) :=
     { toFun:=fun a=>⟨a.val ^^^ 1,ay a.isLt h1⟩
       invFun:=fun a=>⟨a.val ^^^ 1,ay a.isLt h1⟩
       left_inv:=fun a=>Fin.ext (by simp)
       right_inv:=fun a=>Fin.ext (by simp) }
   have dp:(∑ a:Fin (4 ^ n),
       if a.val ≠ 0/\a.val ≠ 1/\(a.val ^^^ 1) < a.val/\ad n 1 a.val=false then
         (if ah n a.val (a.val ^^^ 1) % 4=0 then (1:ℝ) else -1) *
           y a*y ⟨a.val ^^^ 1,ay a.isLt h1⟩
       else 0)=dP n h1 y:=by
     unfold dP;e1 Fintype.sum_equiv c0 _ _ fun a=>?_;have ds:ad n 1 (a.val ^^^ 1)=ad n 1 a.val:=bX n 1 a.val;have du:(a.val ^^^ 1) ^^^ 1=a.val:=by simp
     have bx:(a.val ≠ 0/\a.val ≠ 1/\(a.val ^^^ 1) < a.val/\ad n 1 a.val=false) ↔
         (2<=(a.val ^^^ 1)/\(a.val ^^^ 1) < ((a.val ^^^ 1) ^^^ 1)/\ad n 1 (a.val ^^^ 1)=false):=by
       rw[ds,du];constructor
       . rintro ⟨h0,h1',hlt,hs⟩
         e1 ⟨?_,hlt,hs⟩
         by_contra h2
         have dv:a.val ^^^ 1=0 ∨ a.val ^^^ 1=1:=by o1
         rcases dv with dv | dv
         . a1 h1';have:=sm (· ^^^ 1) dv;simp at this;x1 this
         . a1 h0;have:=sm (· ^^^ 1) dv;simp at this;x1 sm Fin.val this
       . rintro ⟨h2,hlt,hs⟩
         x1 ⟨by o1,by o1,hlt,hs⟩
     by_cases hc:a.val ≠ 0/\a.val ≠ 1/\(a.val ^^^ 1) < a.val/\ad n 1 a.val=false
     . have hc':=bx.mp hc
       rw[sk hc];change _ = if 2<=(a.val ^^^ 1)/\(a.val ^^^ 1) < ((a.val ^^^ 1) ^^^ 1)/\ad n 1 (a.val ^^^ 1)=false then _ else 0
       rw[sk hc'];dsimp only [c0,Equiv.coe_fn_mk];have eq:ah n a.val (a.val ^^^ 1) % 4=ah n (a.val ^^^ 1) ((a.val ^^^ 1) ^^^ 1) % 4:=by
         rw[du];x1 cI n a.val (a.val ^^^ 1) (eE n a.val hc.2.2.2)
       have bz:(⟨(a.val ^^^ 1) ^^^ 1,ay (ay a.isLt h1) h1⟩:Fin (4 ^ n))=a:=Fin.ext du;rw[eq,bz];ring
     . have hc':¬(2<=(a.val ^^^ 1)/\(a.val ^^^ 1) < ((a.val ^^^ 1) ^^^ 1)/\ad n 1 (a.val ^^^ 1)=false) :=
         fun h=>hc (bx.mpr h)
       rw[sl hc];change 0=if 2<=(a.val ^^^ 1)/\(a.val ^^^ 1) < ((a.val ^^^ 1) ^^^ 1)/\ad n 1 (a.val ^^^ 1)=false then _ else 0
       rw[sl hc']
   have bk:(∑ a:Fin (4 ^ n),
       if a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false then
         (if ah n a.val (a.val ^^^ 1) % 4=0 then (1:ℝ) else -1) *
           y a*y ⟨a.val ^^^ 1,ay a.isLt h1⟩
       else 0) =
       dP n h1 y +
       (∑ a:Fin (4 ^ n),
         if a.val ≠ 0/\a.val ≠ 1/\(a.val ^^^ 1) < a.val/\ad n 1 a.val=false then
           (if ah n a.val (a.val ^^^ 1) % 4=0 then (1:ℝ) else -1) *
             y a*y ⟨a.val ^^^ 1,ay a.isLt h1⟩
         else 0):=by
     unfold dP;rw[← qn];a1 qj rfl;intro a _;have bm:a.val ≠ a.val ^^^ 1:=by
       intro h;have:=sm (a.val ^^^ ·) h;simp at this
     by_cases hbase:a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false
     . by_cases hlt:a.val < a.val ^^^ 1
       . have fl:¬(a.val ^^^ 1 < a.val):=by o1
         have h2:2<=a.val:=by o1
         have ab:2<=a.val/\a.val < a.val ^^^ 1/\ad n 1 a.val=false:=⟨h2,hlt,hbase.2.2⟩;have ak:¬(a.val ≠ 0/\a.val ≠ 1/\a.val ^^^ 1 < a.val/\ad n 1 a.val=false):=fun hh=>fl hh.2.2.1;rw[sk hbase,sk ab,sl ak,sr]
       . have dp':a.val ^^^ 1 < a.val:=by o1
         have ab:¬(2<=a.val/\a.val < a.val ^^^ 1/\ad n 1 a.val=false):=fun hh=>hlt hh.2.1;have ak:a.val ≠ 0/\a.val ≠ 1/\a.val ^^^ 1 < a.val/\ad n 1 a.val=false:=⟨hbase.1,hbase.2.1,dp',hbase.2.2⟩;rw[sk hbase,sl ab,sk ak,st]
     . have ab:¬(2<=a.val/\a.val < a.val ^^^ 1/\ad n 1 a.val=false):=fun hh=>hbase ⟨by o1,by o1,hh.2.2⟩
       have ak:¬(a.val ≠ 0/\a.val ≠ 1/\a.val ^^^ 1 < a.val/\ad n 1 a.val=false):=fun hh=>hbase ⟨hh.1,hh.2.1,hh.2.2.2⟩;rw[sl hbase,sl ab,sl ak,sr]
   rw[bk,dp];ring
 rw[show ((ae n 1*aG n y*aG n y).trace).re / (2*(2 ^ n:ℝ)) =
       (((ae n 1*aG n y*aG n y).trace).re / (2 ^ n:ℝ)) / 2 by ring,
     a2,cs]
 ring
lemma gi (m:Nat) (c_sub:ℝ) (y:Fin (4 ^ (m+1))->ℝ) :
   have bm:1 < 4 ^ (m+1):=by
     have:1<=4 ^ m:=qY _ _ (by d1)
     have:4 ^ (m+1)=4*4 ^ m:=by ring
     omega
   bK m c_sub y =
     c_sub*(1 - y ⟨1,bm⟩) ^ 2 -
     ((aG (m+1) y*aG (m+1) y).trace).re / (2 ^ (m+1):ℝ) -
     2*dP (m+1) bm y:=by
 intro bm;rw[jf];unfold bK dP;have bc:∀ a:Fin (4 ^ (m+1)),
     (a.val ≠ 0/\a.val ≠ 1/\ad (m+1) 1 a.val=false) ↔
     ∃ q:Fin (4 ^ m),q.val ≠ 0/\(a.val=aU m q.val ∨ a.val=aU m q.val+1):=by
   intro a;have db:ad (m+1) 1 a.val=false ↔ (a.val / 2 ^ (m+1)) % 2=0:=by
     rw[bw];have du:ai (m+1) 1 0=1:=by
       a1 Fin.ext;s1[ai,sz,rg,sr,rX]
       rw[qq (qv (by o1))]
     have dv:∀ k:Fin m,ai (m+1) 1 (k.val+1)=0:=by
       intro k;a1 Fin.ext;s1[ai,Fin.val_zero];rw[qq (qv (by o1)),qq (qv (by o1))]
     rw[Fin.sum_univ_succ];have cs:∑ x:Fin m,(if dm (ai (m+1) 1 (x.val+1)) (ai (m+1) a.val (x.val+1))=true then 1 else 0)=0:=by
       a1 qE;intro k _;rw[dv k];simp[dm]
     rw[Fin.val_zero,du,
         show (∑ x:Fin m,if dm (ai (m+1) 1 x.succ.val) (ai (m+1) a.val x.succ.val)=true then 1 else 0)=0 from cs,
         sr]
     have hd:(ai (m+1) a.val 0).val=a.val % 2+2*((a.val / 2 ^ (m+1)) % 2):=by
       simp[ai]
     set x0:=a.val % 2;set z0:=(a.val / 2 ^ (m+1)) % 2
     have hn:x0 < 2:=qp _ (by d1);have ax:z0 < 2:=qp _ (by d1);have c0:(if dm 1 (x0+2*z0)=true then 1 else 0)=z0:=by
       interval_cases x0 <;> interval_cases z0 <;> decide
     rw[hd,show (1:Fin 4).val=1 from rfl,c0];interval_cases z0 <;> decide
   have br:∀ q:Fin (4 ^ m),q.val ≠ 0->2<=aU m q.val:=by
     intro q az;unfold aU;by_cases hmod:q.val % 2 ^ m=0
     . have eq:1<=q.val / 2 ^ m:=by
         by_contra h
         have h0:q.val / 2 ^ m=0:=Nat.eq_zero_of_not_pos h;have hr:=ra q.val (2 ^ m);rw[hmod,h0,so,sr] at hr;x1 az hr.symm
       have fl:4<=2 ^ (m+2):=by
         rw[show 2 ^ (m+2)=4*2 ^ m by ring]
         have:1<=2 ^ m:=rB;omega
       have go:1*4<=(q.val / 2 ^ m)*2 ^ (m+2):=Nat.mul_le_mul eq fl;omega
     . omega
   constructor
   . rintro ⟨ha0,ha1,hs⟩
     have ax:(a.val / 2 ^ (m+1)) % 2=0:=db.mp hs;set x0:=a.val % 2;set xr:=(a.val / 2) % 2 ^ m;set zr:=(a.val / 2 ^ (m+2)) % 2 ^ m;have ht:xr < 2 ^ m:=qp _ (by p1);have hu:zr < 2 ^ m:=qp _ (by p1);have hw:4 ^ m=2 ^ m*2 ^ m:=by rw[← mul_pow];norm_num
     have hb:xr+zr*2 ^ m < 4 ^ m:=by
       have hx:zr*2 ^ m<=(2 ^ m - 1)*2 ^ m:=q5 _ (rN hu);have hc:1<=2 ^ m:=rB;have h3:(2 ^ m - 1)*2 ^ m+2 ^ m=2 ^ m*2 ^ m:=by zify [hc];ring
       omega
     let q:Fin (4 ^ m):=⟨xr+zr*2 ^ m,hb⟩;have hy:a.val < 2 ^ (2*(m+1)):=by
       have:4 ^ (m+1)=2 ^ (2*(m+1)):=by rw[pow_mul];norm_num
       omega
     have b1:a.val=x0+2*xr+zr*2 ^ (m+2):=by
       have h1:a.val=x0+2*(a.val / 2):=(ra a.val 2).symm;have h2:a.val / 2=xr+2 ^ m*((a.val / 2) / 2 ^ m):=(ra (a.val / 2) (2 ^ m)).symm;have h3:(a.val / 2) / 2 ^ m=a.val / 2 ^ (m+1):=by
         rw[qw,show 2*2 ^ m=2 ^ (m+1) by ring]
       have h4:a.val / 2 ^ (m+1)=2*((a.val / 2 ^ (m+1)) / 2):=by o1
       have h5:(a.val / 2 ^ (m+1)) / 2=a.val / 2 ^ (m+2):=by
         rw[qw,show 2 ^ (m+1)*2=2 ^ (m+2) by ring]
       have h6:a.val / 2 ^ (m+2) < 2 ^ m:=by
         rw[q1 (by p1)];have:2 ^ m*2 ^ (m+2)=2 ^ (2*(m+1)):=by rw[← pow_add];congr 1;omega
         omega
       have h7:zr=a.val / 2 ^ (m+2):=qW h6;have hz:2 ^ (m+2)=4*2 ^ m:=by ring
       calc a.val=x0+2*(a.val / 2):=h1
         _ = x0+2*(xr+2 ^ m*(a.val / 2 ^ (m+1))):=by rw[h2,h3]
         _ = x0+2*(xr+2 ^ m*(2*zr)):=by rw[h4,h5,← h7]
         _ = x0+2*xr+zr*(4*2 ^ m):=by ring
         _ = x0+2*xr+zr*2 ^ (m+2):=by rw[← hz]
     have hf:aU m q.val=2*xr+zr*2 ^ (m+2):=by
       unfold aU;have hm:(xr+zr*2 ^ m) % 2 ^ m=xr:=by rw[qZ,qW ht]
       have hd:(xr+zr*2 ^ m) / 2 ^ m=zr:=by
         rw[qF _ _ (by p1),qq ht,st]
       dsimp only [q];rw[hm,hd];ring
     e1 ⟨q,?_,?_⟩
     . intro az
       have:xr=0/\zr=0:=by
         dsimp [q] at az;have:zr*2 ^ m=0:=by o1
         have hg:zr=0:=(mul_eq_zero.mp this).resolve_right (by p1);omega
       rw[this.1,this.2] at b1;omega
     . by_cases hn:x0=0
       . left;omega
       . have:x0=1:=by o1
         right;omega
   . rintro ⟨q,az,h | h⟩
     . have a0:=cG m q.val
       have ax:(a.val / 2 ^ (m+1)) % 2=0:=by
         rw[h];have:=sm Fin.val a0;simp[ai] at this;omega
       have bs:=br q az;x1 ⟨by o1,by o1,db.mpr ax⟩
     . have a0:=cz m q.val
       have ax:(a.val / 2 ^ (m+1)) % 2=0:=by
         rw[h];have:=sm Fin.val a0;simp[ai] at this;omega
       have bs:=br q az;x1 ⟨by o1,by o1,db.mpr ax⟩
 have bx:∀ q:Nat,aU m q+1=aU m q ^^^ 1:=by
   intro q;have ab:=bP m q;a1 qA;intro i;cases i with
   | zero=>simp[Nat.testBit_zero]
   | succ i =>
     rw[qQ];have h1:Nat.testBit 1 (i+1)=false:=by
       rw[Nat.testBit_eq_decide_div_mod_eq,qq (qv (by o1))];decide
     have h2:(aU m q+1) / 2 ^ (i+1)=aU m q / 2 ^ (i+1):=by
       rw[show 2 ^ (i+1)=2*2 ^ i by ring,← qw,← qw]
       congr 1;omega
     simp[h1,Nat.testBit_eq_decide_div_mod_eq,h2]
 have a2:∀ q:Nat,ah (m+1) (aU m q) (aU m q+1) % 4=0:=by
   intro q;rw[i1];have dp:∀ d:Fin 4,jh d.val d.val=0:=by intro d;fin_cases d <;> decide
   have ds:∀ k:Fin (m+1),
       jh (ai (m+1) (aU m q) k.val).val (ai (m+1) (aU m q+1) k.val).val=0:=by
     intro k;e1 Fin.cases ?_ (fun j=>?_) k
     . rw[Fin.val_zero,cG,cz];decide
     . rw[Fin.val_succ,cH m q j.val j.isLt,
           dc m q j.val j.isLt]
       x1 dp _
   s1[ds,Finset.sum_const_zero,Nat.zero_mod]
 have bz:∀ q₁ q₂:Fin (4 ^ m),aU m q₁.val=aU m q₂.val->q₁=q₂:=by
   intro q₁ q₂ h;a1 Fin.ext;have hH:q₁.val % 2 ^ m < 2 ^ m:=qp _ (by p1);have hM:q₂.val % 2 ^ m < 2 ^ m:=qp _ (by p1);have h1:(aU m q₁.val / 2) % 2 ^ m=q₁.val % 2 ^ m:=by
     unfold aU;rw[show q₁.val % 2 ^ m*2+q₁.val / 2 ^ m*2 ^ (m+2) =
           (q₁.val % 2 ^ m+(q₁.val / 2 ^ m*2)*2 ^ m)*2 by ring,
         sh _ (by d1),qZ,qW hH]
   have h2:(aU m q₂.val / 2) % 2 ^ m=q₂.val % 2 ^ m:=by
     unfold aU;rw[show q₂.val % 2 ^ m*2+q₂.val / 2 ^ m*2 ^ (m+2) =
           (q₂.val % 2 ^ m+(q₂.val / 2 ^ m*2)*2 ^ m)*2 by ring,
         sh _ (by d1),qZ,qW hM]
   have hN:aU m q₁.val / 2 ^ (m+2)=q₁.val / 2 ^ m:=by
     unfold aU;have bi:q₁.val % 2 ^ m*2 < 2 ^ (m+2):=by
       rw[show 2 ^ (m+2)=4*2 ^ m by ring];omega
     rw[qF _ _ (by p1),qq bi,st]
   have hP:aU m q₂.val / 2 ^ (m+2)=q₂.val / 2 ^ m:=by
     unfold aU;have bi:q₂.val % 2 ^ m*2 < 2 ^ (m+2):=by
       rw[show 2 ^ (m+2)=4*2 ^ m by ring];omega
     rw[qF _ _ (by p1),qq bi,st]
   have b2:q₁.val % 2 ^ m=q₂.val % 2 ^ m:=by rw[← h1,h,h2]
   have ca:q₁.val / 2 ^ m=q₂.val / 2 ^ m:=by rw[← hN,h,hP]
   have hS:=ra q₁.val (2 ^ m);have hU:=ra q₂.val (2 ^ m);rw[← hS,← hU,b2,ca]
 let mkA (q:Fin (4 ^ m)):Fin (4 ^ (m+1)):=⟨aU m q.val,dQ q.isLt⟩;let mkB (q:Fin (4 ^ m)):Fin (4 ^ (m+1)):=⟨aU m q.val+1,by
   have bi:=dQ q.isLt;have ab:=bP m q.val;have hh:4 ^ (m+1) % 2=0:=by rw[show 4 ^ (m+1)=2*(2*4 ^ m) by ring];x1 rf 2 _
   omega⟩
 have cp:∑ a:Fin (4 ^ (m+1)),
     (if a.val ≠ 0/\a.val ≠ 1/\ad (m+1) 1 a.val=false then (y a) ^ 2 else 0) =
     ∑ q ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ m)),((y (mkA q)) ^ 2+(y (mkB q)) ^ 2):=by
   have bk:∑ a:Fin (4 ^ (m+1)),
       (if a.val ≠ 0/\a.val ≠ 1/\ad (m+1) 1 a.val=false then (y a) ^ 2 else 0) =
       (∑ a:Fin (4 ^ (m+1)),if a.val % 2=0/\a.val ≠ 0/\a.val ≠ 1/\ad (m+1) 1 a.val=false then (y a) ^ 2 else 0) +
       (∑ a:Fin (4 ^ (m+1)),if a.val % 2 ≠ 0/\a.val ≠ 0/\a.val ≠ 1/\ad (m+1) 1 a.val=false then (y a) ^ 2 else 0):=by
     rw[← qn];a1 qj rfl;intro a _;by_cases hp:a.val % 2=0 <;> simp[hp]
   have c1:(∑ a:Fin (4 ^ (m+1)),if a.val % 2=0/\a.val ≠ 0/\a.val ≠ 1/\ad (m+1) 1 a.val=false then (y a) ^ 2 else 0) =
       ∑ q ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ m)),(y (mkA q)) ^ 2:=by
     rw[← rF];symm;e1 rH (fun q _=>mkA q) ?_ ?_ ?_ (fun _ _=>rfl)
     . intro q hq
       rw[q8];have az:q.val ≠ 0:=fun h=>(Finset.mem_erase.mp hq).1 (Fin.ext h);have ak:=(bc (mkA q)).mpr ⟨q,az,Or.inl rfl⟩;x1 ⟨qk _,bP m q.val,ak⟩
     . intro q₁ _ q₂ _ h
       x1 bz q₁ q₂ (sm Fin.val h)
     . intro a ha
       rw[q8] at ha;rcases (bc a).mp ha.2.2 with ⟨q,az,hA | hB⟩
       . x1 ⟨q,Finset.mem_erase.mpr ⟨fun h=>az (sm Fin.val h),qk _⟩,Fin.ext hA.symm⟩
       . exfalso;have ab:=bP m q.val;omega
   have c2:(∑ a:Fin (4 ^ (m+1)),if a.val % 2 ≠ 0/\a.val ≠ 0/\a.val ≠ 1/\ad (m+1) 1 a.val=false then (y a) ^ 2 else 0) =
       ∑ q ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ m)),(y (mkB q)) ^ 2:=by
     rw[← rF];symm;e1 rH (fun q _=>mkB q) ?_ ?_ ?_ (fun _ _=>rfl)
     . intro q hq
       rw[q8];have az:q.val ≠ 0:=fun h=>(Finset.mem_erase.mp hq).1 (Fin.ext h);have ak:=(bc (mkB q)).mpr ⟨q,az,Or.inr rfl⟩;have hi:(aU m q.val+1) % 2 ≠ 0:=by have:=bP m q.val;omega
       x1 ⟨qk _,hi,ak⟩
     . intro q₁ _ q₂ _ h
       have hv:aU m q₁.val+1=aU m q₂.val+1:=sm Fin.val h;x1 bz q₁ q₂ (by o1)
     . intro a ha
       rw[q8] at ha;rcases (bc a).mp ha.2.2 with ⟨q,az,hA | hB⟩
       . exfalso;have ab:=bP m q.val;omega
       . x1 ⟨q,Finset.mem_erase.mpr ⟨fun h=>az (sm Fin.val h),qk _⟩,Fin.ext hB.symm⟩
   rw[bk,c1,c2,← qn]
 have da:∑ a:Fin (4 ^ (m+1)),
     (if 2<=a.val/\a.val < (a.val ^^^ 1)/\ad (m+1) 1 a.val=false then
       (if ah (m+1) a.val (a.val ^^^ 1) % 4=0 then (1:ℝ) else -1) *
         y a*y ⟨a.val ^^^ 1,ay a.isLt bm⟩
     else 0) =
     ∑ q ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ m)),y (mkA q)*y (mkB q):=by
   have b0:∀ u:Nat,u < (u ^^^ 1) ↔ u % 2=0:=by
     intro u;have hj:u ^^^ 1=if u % 2=0 then u+1 else u - 1:=by
       by_cases hp:u % 2=0
       . rw[sk hp]
         a1 qA;intro i
         cases i with
         | zero=>simp[Nat.testBit_zero]
         | succ i =>
           rw[qQ];have h1:Nat.testBit 1 (i+1)=false:=by
             rw[Nat.testBit_eq_decide_div_mod_eq,qq (qv (by o1))];decide
           have h2:(u+1) / 2 ^ (i+1)=u / 2 ^ (i+1):=by
             rw[show 2 ^ (i+1)=2*2 ^ i by ring,← qw,← qw];congr 1;omega
           simp[h1,Nat.testBit_eq_decide_div_mod_eq,h2]
       . rw[sl hp]
         have h1:(u - 1) % 2=0:=by o1
         have hV:(u - 1) ^^^ 1=u:=by
           a1 qA;intro i
           cases i with
           | zero=>simp[Nat.testBit_zero];omega
           | succ i =>
             rw[qQ];have hY:Nat.testBit 1 (i+1)=false:=by
               rw[Nat.testBit_eq_decide_div_mod_eq,qq (qv (by o1))];decide
             have h2:(u - 1) / 2 ^ (i+1)=u / 2 ^ (i+1):=by
               rw[show 2 ^ (i+1)=2*2 ^ i by ring,← qw,← qw];congr 1;omega
             simp[hY,Nat.testBit_eq_decide_div_mod_eq,h2]
         have:=sm (· ^^^ 1) hV
         simpa using this.symm
     rw[hj];split_ifs <;> omega
   rw[← rF];symm;e1 rH (fun q _=>mkA q) ?_ ?_ ?_ ?_
   . intro q hq
     rw[q8];have az:q.val ≠ 0:=fun h=>(Finset.mem_erase.mp hq).1 (Fin.ext h);have ak:=(bc (mkA q)).mpr ⟨q,az,Or.inl rfl⟩;x1 ⟨qk _,by o1,(b0 _).mpr (bP m q.val),ak.2.2⟩
   . intro q₁ _ q₂ _ h
     x1 bz q₁ q₂ (sm Fin.val h)
   . intro a ha
     rw[q8] at ha;have ab:a.val % 2=0:=(b0 a.val).mp ha.2.2.1;rcases (bc a).mp ⟨by o1,by o1,ha.2.2.2⟩ with ⟨q,az,hA | hB⟩
     . x1 ⟨q,Finset.mem_erase.mpr ⟨fun h=>az (sm Fin.val h),qk _⟩,Fin.ext hA.symm⟩
     . exfalso;have:=bP m q.val;omega
   . intro q _
     have h8:(mkA q).val ^^^ 1=(mkB q).val:=(bx q.val).symm;have hk:(⟨(mkA q).val ^^^ 1,ay (mkA q).isLt bm⟩:Fin (4 ^ (m+1)))=mkB q:=Fin.ext h8;have ih:ah (m+1) (mkA q).val ((mkA q).val ^^^ 1) % 4=0:=by
       rw[h8];x1 a2 q.val
     s1[ih,↓reduceIte,sv,hk]
 rw[cp,da];have hl:∑ q ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ m)),(y (mkA q)+y (mkB q)) ^ 2 =
     (∑ q ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ m)),((y (mkA q)) ^ 2+(y (mkB q)) ^ 2)) +
     2*(∑ q ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ m)),y (mkA q)*y (mkB q)):=by
   rw[qu,← qn];a1 qj rfl;intro q _;ring
 change c_sub*(1 - y ⟨1,bm⟩) ^ 2 - ∑ q ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ m)),(y (mkA q)+y (mkB q)) ^ 2=_;rw[hl];ring
lemma bH {m:Nat} (v:Fin (4 ^ (m+1))) (hv:ad (m+1) 1 v.val=false)
  (y:Fin (4 ^ (m+1))->ℝ) :
  let ab:Fin (4 ^ (m+1)):=⟨1,by
   have:1<=4 ^ m:=qY _ _ (by d1)
   have:4 ^ (m+1)=4*4 ^ m:=by ring
   omega⟩
  1 - (as (ba (m+1) v) y ab) ^ 2=1 - (y ab) ^ 2:=by
 intro ab;have ak:=cA ab.isLt v hv;dsimp only [as];rw[show (ba (m+1) v).val (ab,false)=(ab,false) from ak];simp
lemma e3 {n:Nat} (h1:1 < 4 ^ n) (v:Fin (4 ^ n)) (hv:ad n 1 v.val=false)
  (y:Fin (4 ^ n)->ℝ) :
  dP n h1 (as (ba n v) y)=dP n h1 y:=by
 rw[← je h1,← je h1];have hU:=ce n v;have ak:=cA h1 v hv;have ax:bB n v*ae n 1*(bB n v)ᴴ=ae n 1:=by
  have:=hU.2.2 ⟨1,h1⟩;simp[ak] at this;x1 this
 have az:=bY h1 hU ak y;have ab:=c8 hU.2.1 (c8 hU.2.1 ax az) az;rw[di hU.2.1 ab]
lemma a8 {m:Nat} (c_sub:ℝ) (v:Fin (4 ^ (m+1))) (hv:ad (m+1) 1 v.val=false)
  (y:Fin (4 ^ (m+1))->ℝ) :
  bK m c_sub (as (ba (m+1) v) y)=bK m c_sub y:=by
 have ak:1 < 4 ^ (m+1):=by
  have:1<=4 ^ m:=qY _ _ (by d1)
  have:4 ^ (m+1)=4*4 ^ m:=by ring
  omega
 rw[gi,gi];have hU:=ce (m+1) v;have ax:=cA ak v hv;have az:as (ba (m+1) v) y ⟨1,ak⟩=y ⟨1,ak⟩:=by
  dsimp only [as];rw[ax];simp
 have a0:=bY ak hU ax y;have ab:(aG (m+1) (as (ba (m+1) v) y) *
    aG (m+1) (as (ba (m+1) v) y)).trace =
   (aG (m+1) y*aG (m+1) y).trace :=
  di hU.2.1 (c8 hU.2.1 a0 a0)
 rw[az,ab,e3 ak v hv y]
noncomputable def lK (n:Nat) (y:Fin (4 ^ n)->ℝ):ℝ :=
 ((cB n y*cB n y*cB n y).trace).re / (6*(2 ^ n:ℝ))
lemma lv {n:Nat} (v:Fin (4 ^ n)) (y:Fin (4 ^ n)->ℝ) :
  lK n (as (ba n v) y)=lK n y:=by
 unfold lK;have hU:=ce n v;have hM:=gQ hU y;have h3:=c8 hU.2.1 (c8 hU.2.1 hM hM) hM;rw[di hU.2.1 h3]
noncomputable def gE (n:Nat) (y:Fin (4 ^ n)->ℝ):ℝ :=
 ((ae n 1*aG n y*aG n y*aG n y).trace).re / (6*(2 ^ n:ℝ))
noncomputable def f0 (n:Nat) (y:Fin (4 ^ n)->ℝ):ℝ :=
 ((ae n 1*aG n y*bo n y*bo n y).trace).re / (2*(2 ^ n:ℝ))
lemma i7 {n:Nat} (h1:1 < 4 ^ n) (v:Fin (4 ^ n)) (hv:ad n 1 v.val=false)
  (y:Fin (4 ^ n)->ℝ) :
  gE n (as (ba n v) y)=gE n y:=by
 unfold gE;have hU:=ce n v;have ab:=cA h1 v hv;have ak:bB n v*ae n 1*(bB n v)ᴴ=ae n 1:=by
  have:=hU.2.2 ⟨1,h1⟩;simp[ab] at this;x1 this
 have ax:=bY h1 hU ab y;have h4:=c8 hU.2.1 (c8 hU.2.1 (c8 hU.2.1 ak ax) ax) ax;rw[di hU.2.1 h4]
lemma fY {n:Nat} (h1:1 < 4 ^ n) (v:Fin (4 ^ n)) (hv:ad n 1 v.val=false)
  (y:Fin (4 ^ n)->ℝ) :
  f0 n (as (ba n v) y)=f0 n y:=by
 unfold f0;have hU:=ce n v;have ab:=cA h1 v hv;have ak:bB n v*ae n 1*(bB n v)ᴴ=ae n 1:=by
  have:=hU.2.2 ⟨1,h1⟩;simp[ab] at this;x1 this
 have ax:=bY h1 hU ab y;have az:=dw h1 hU ab y;have h4:=c8 hU.2.1 (c8 hU.2.1 (c8 hU.2.1 ak ax) az) az;rw[di hU.2.1 h4]
lemma fA {n:Nat} (h1:1 < 4 ^ n) (v:Fin (4 ^ n)) (hv:ad n 1 v.val=false)
  (y:Fin (4 ^ n)->ℝ) :
  ((aG n (as (ba n v) y)*aG n (as (ba n v) y)).trace).re / (2 ^ n:ℝ) =
   ((aG n y*aG n y).trace).re / (2 ^ n:ℝ):=by
 have hU:=ce n v;have ab:=cA h1 v hv;have ak:=bY h1 hU ab y;rw[di hU.2.1 (c8 hU.2.1 ak ak)]
lemma fz {n:Nat} (h1:1 < 4 ^ n) (v:Fin (4 ^ n)) (hv:ad n 1 v.val=false)
  (y:Fin (4 ^ n)->ℝ) :
  ((bo n (as (ba n v) y)*bo n (as (ba n v) y)).trace).re / (2 ^ n:ℝ) =
   ((bo n y*bo n y).trace).re / (2 ^ n:ℝ):=by
 have hU:=ce n v;have ab:=cA h1 v hv;have ak:=dw h1 hU ab y;rw[di hU.2.1 (c8 hU.2.1 ak ak)]
lemma fX {n:Nat} (σ:b9 n) (y:Fin (4 ^ n)->ℝ) :
   ∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),(as σ y a) ^ 2 =
     ∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),(y a) ^ 2:=by
 let e:=cl σ;have h0:e ⟨0,by p1⟩=⟨0,by p1⟩:=eJ σ;e1 rH (fun a _=>e a) ?_ (fun _ _ _ _ h=>e.injective h) ?_ ?_
 . intro a ha
   rw[Finset.mem_erase] at ha ⊢;x1 ⟨fun h=>ha.1 (e.injective (h.trans h0.symm)),qk _⟩
 . intro b hb
   e1 ⟨e.symm b,?_,e.apply_symm_apply b⟩
   rw[Finset.mem_erase] at hb ⊢;e1 ⟨fun h=>hb.1 ?_,qk _⟩;have:=sm e h;rw[e.apply_symm_apply,h0] at this;x1 this
 . intro a _
   s1[as,e,cl,Equiv.coe_fn_mk];cases (σ.val (a,false)).2 <;> simp
end TraceInvariance
section ReynoldsAndWitnesses
noncomputable def ac (n:Nat) (f:(Fin (4 ^ n)->ℝ)->ℝ) (y:Fin (4 ^ n)->ℝ):ℝ :=
 (1 / (Fintype.card (eI n):ℝ))*∑ γ:eI n,f (as γ.val y)
lemma iH (n:Nat):0 < Fintype.card (eI n) :=
 Fintype.card_pos_iff.mpr ⟨1⟩
lemma jj (n:Nat) (v:Fin (4 ^ n)):e5 n v ∈ eI n :=
 Subgroup.subset_closure (Or.inl ⟨v,rfl⟩)
lemma i5 (n:Nat) (v:Fin (4 ^ n)):ba n v ∈ eI n :=
 Subgroup.subset_closure (Or.inr ⟨v,rfl⟩)
lemma gO (n:Nat) (c:ℝ) (y:Fin (4 ^ n)->ℝ) :
  ac n (fun _=>c) y=c:=by
 unfold ac;s1[rK,q3,nsmul_eq_mul];have hc:(Fintype.card (eI n):ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (sy (iH n));field_simp [hc]
lemma fO (n:Nat) (f g:(Fin (4 ^ n)->ℝ)->ℝ) (y:Fin (4 ^ n)->ℝ) :
  ac n (fun z=>f z+g z) y=ac n f y+ac n g y:=by
 unfold ac;rw[qn,mul_add]
lemma eB (n:Nat) (c:ℝ) (f:(Fin (4 ^ n)->ℝ)->ℝ) (y:Fin (4 ^ n)->ℝ) :
  ac n (fun z=>c*f z) y=c*ac n f y:=by
 unfold ac;rw[← qu];ring
lemma fN {ι:Type*} (n:Nat) (s:Finset ι) (f:ι->(Fin (4 ^ n)->ℝ)->ℝ)
  (y:Fin (4 ^ n)->ℝ) :
  ac n (fun z=>∑ i ∈ s,f i z) y=∑ i ∈ s,ac n (f i) y:=by
 unfold ac;rw[qJ,qu]
lemma l6 {n:Nat} {f:(Fin (4 ^ n)->ℝ)->ℝ} {y:Fin (4 ^ n)->ℝ}
  (hf:∀ z,bM n z->0<=f z) (hy:bM n y) :
  0<=ac n f y:=by
 unfold ac;e1 sx (by p1) (ri fun γ _=>hf _ (lM hy γ))
lemma lp {n:Nat} (γ:eI n) (f:(Fin (4 ^ n)->ℝ)->ℝ) (y:Fin (4 ^ n)->ℝ) :
  ac n (fun z=>f (as γ.val z)) y=ac n f y:=by
 unfold ac;congr 1;let e:eI n ≃ eI n:=Equiv.mulRight γ;e1 Fintype.sum_equiv e _ _ fun τ=>?_;change f (as γ.val (as τ.val y))=f (as (τ*γ).val y);rw[Subgroup.coe_mul,lE]
lemma gP {n:Nat} (v:Fin (4 ^ n)) (f:(Fin (4 ^ n)->ℝ)->ℝ) (y:Fin (4 ^ n)->ℝ) :
  ac n (fun z=>f (as (ba n v) z)) y=ac n f y :=
 lp ⟨ba n v,i5 n v⟩ f y
lemma lo {n:Nat} (v:Fin (4 ^ n)) (f:(Fin (4 ^ n)->ℝ)->ℝ) (y:Fin (4 ^ n)->ℝ) :
  ac n (fun z=>f (as (e5 n v) z)) y=ac n f y :=
 lp ⟨e5 n v,jj n v⟩ f y
lemma gs {n x:Nat} (hx0:x ≠ 0) (hx:x < 4 ^ n) :
   ∃ p:Fin (4 ^ n),ad n p.val x=true:=by
 have bs:x < 2 ^ (2*n):=by
   have:4 ^ n=2 ^ (2*n):=by rw[pow_mul];norm_num
   omega
 have ak:∃ t < 2*n,x.testBit t=true:=by
   by_contra hall;push Not at hall
   a1 hx0
   a1 qA;intro t
   by_cases ht:t < 2*n
   . simp[Bool.eq_false_iff.mpr (hall t ht)]
   . have bx:2 ^ (2*n)<=2 ^ t:=rd (by d1) (by o1)
     simp[Nat.testBit_lt_two_pow (lt_of_lt_of_le bs bx)]
 rcases ak with ⟨t,ht,hbt⟩;let q:Nat:=if t < n then t else t - n
 have hq:q < n:=by dsimp [q];split_ifs <;> omega
 let bc:Nat:=if t < n then 2 ^ (n+q) else 2 ^ q
 have a0:bc < 4 ^ n:=by
   have h4:4 ^ n=2 ^ (2*n):=by rw[pow_mul];norm_num
   rw[h4];dsimp [bc];split_ifs
   . x1 ru (by d1) (by o1)
   . x1 ru (by d1) (by o1)
 e1 ⟨⟨bc,a0⟩,?_⟩
 rw[bw];have ax:∀ k:Fin n,ai n bc k.val =
     if k.val=q then (if t < n then 2 else 1) else 0:=by
   intro k;a1 Fin.ext;have ab:∀ u m:Nat,(2 ^ u / 2 ^ m) % 2=if u=m then 1 else 0:=by
     intro u m;by_cases h:u=m
     . subst h;rw[sk rfl,Nat.div_self (by p1)]
     . rw[sl h]
       by_cases hlt:u < m
       . rw[qq (ru (by d1) hlt)]
       . have bz:m+1<=u:=by o1
         have bi:2 ^ u / 2 ^ m=2 ^ (u - m):=by
           have:2 ^ u=2 ^ (u - m)*2 ^ m:=by rw[← pow_add,Nat.sub_add_cancel (by o1)]
           rw[this,sh _ (by p1)]
         rw[bi,show 2 ^ (u - m)=2*2 ^ (u - m - 1) by rw[← pow_succ'];congr 1;omega]
         x1 rf 2 _
   s1[ai,bc];by_cases ht_lt:t < n <;> by_cases hk_eq:k.val=q
   . s1[ht_lt,hk_eq,↓reduceIte]
     rw[← hk_eq,ab (n+k.val) k.val,ab (n+k.val) (n+k.val),sl (by o1),sk rfl];rfl
   . s1[ht_lt,hk_eq,↓reduceIte]
     rw[ab (n+q) k.val,ab (n+q) (n+k.val),sl (by o1),sl (by o1)];rfl
   . s1[ht_lt,hk_eq,↓reduceIte]
     rw[← hk_eq,ab k.val k.val,ab k.val (n+k.val),sk rfl,sl (by o1)];rfl
   . s1[ht_lt,hk_eq,↓reduceIte]
     rw[ab q k.val,ab q (n+k.val),sl (by o1),sl (by o1)];rfl
 have bk:∑ k:Fin n,(if dm (ai n bc k.val).val (ai n x k.val).val=true then 1 else 0) =
     if dm (if t < n then 2 else 1) (ai n x q).val=true then 1 else 0:=by
   rw[← qs _ _ (qk (⟨q,hq⟩:Fin n))];have a2:∑ k ∈ Finset.univ.erase (⟨q,hq⟩:Fin n),
       (if dm (ai n bc k.val).val (ai n x k.val).val=true then 1 else 0)=0:=by
     a1 qE;intro k hk
     have b0:k.val ≠ q:=fun h=>(Finset.mem_erase.mp hk).1 (Fin.ext h);rw[ax k,sl b0];simp[dm]
   rw[a2,sr,ax ⟨q,hq⟩,sk rfl];by_cases ht_lt:t < n <;> simp[ht_lt]
 rw[bk];have b1:(x / 2 ^ t) % 2=1:=by
   rw[Nat.testBit_eq_decide_div_mod_eq] at hbt;simpa using hbt
 set xq:=(x / 2 ^ q) % 2;set zq:=(x / 2 ^ (n+q)) % 2
 have b2:xq < 2:=qp _ (by d1);have ca:zq < 2:=qp _ (by d1);have cp:(ai n x q).val=xq+2*zq:=by simp[ai,xq,zq]
 rw[cp];by_cases ht_lt:t < n
 . have az:q=t:=by simp[q,ht_lt]
   have bm:xq=1:=by dsimp [xq];rw[az];x1 b1
   rw[sk ht_lt,bm];interval_cases zq <;> decide
 . have az:n+q=t:=by dsimp [q];rw[sl ht_lt];omega
   have br:zq=1:=by dsimp [zq];rw[az];x1 b1
   rw[sl ht_lt,br];interval_cases xq <;> decide
lemma bn (n p u v:Nat) :
   ad n p (u ^^^ v)=xor (ad n p u) (ad n p v):=by
 rw[bw,bw,bw];have ak:∀ k:Fin n,
     (if dm (ai n p k.val).val (ai n (u ^^^ v) k.val).val=true then 1 else 0) % 2 =
     ((if dm (ai n p k.val).val (ai n u k.val).val=true then 1 else 0) +
      (if dm (ai n p k.val).val (ai n v k.val).val=true then 1 else 0)) % 2:=by
   intro k;rw[fQ];set dp:=(ai n p k.val).val;set du:=(ai n u k.val).val;set dv:=(ai n v k.val).val;have hp:dp < 4:=(ai n p k.val).isLt;have hu:du < 4:=(ai n u k.val).isLt;have hv:dv < 4:=(ai n v k.val).isLt;interval_cases dp <;> interval_cases du <;> interval_cases dv <;> decide
 have ab:(∑ k:Fin n,if dm (ai n p k.val).val (ai n (u ^^^ v) k.val).val=true then 1 else 0) % 2 =
     ((∑ k:Fin n,if dm (ai n p k.val).val (ai n u k.val).val=true then 1 else 0) +
      (∑ k:Fin n,if dm (ai n p k.val).val (ai n v k.val).val=true then 1 else 0)) % 2:=by
   rw[← qn];have ax:∀ (s:Finset (Fin n)) (f g:Fin n->Nat),(∀ k ∈ s,f k % 2=g k % 2) ->
       (∑ k ∈ s,f k) % 2=(∑ k ∈ s,g k) % 2:=by
     intro s f g az;induction s using Finset.cons_induction with
     | empty=>simp
     | cons x s' hx ih =>
       rw[Finset.sum_cons,Finset.sum_cons,sd,az x (Finset.mem_cons_self _ _),
           ih (fun k hk=>az k (Finset.mem_cons_of_mem hk)),← sd]
   x1 ax Finset.univ _ _ fun k _=>ak k
 rw[ab,sd];set s1:=(∑ k:Fin n,if dm (ai n p k.val).val (ai n u k.val).val=true then 1 else 0) % 2
 set s2:=(∑ k:Fin n,if dm (ai n p k.val).val (ai n v k.val).val=true then 1 else 0) % 2
 have h1:s1 < 2:=qp _ (by d1);have h2:s2 < 2:=qp _ (by d1);interval_cases s1 <;> interval_cases s2 <;> decide
lemma kI {n:Nat} (h1:1 < 4 ^ n) (a:Fin (4 ^ n)) (ha:a.val ≠ 0)
   (y:Fin (4 ^ n)->ℝ) :
   ac n (fun z=>(z a) ^ 2) y=ac n (fun z=>(z ⟨1,h1⟩) ^ 2) y:=by
 have a0:∀ u v:Fin (4 ^ n),ad n u.val v.val=true ->
     ac n (fun z=>(z u) ^ 2) y=ac n (fun z=>(z v) ^ 2) y:=by
   intro u v hs;let w:Fin (4 ^ n):=⟨u.val ^^^ v.val,ay u.isLt v.isLt⟩;have bx:ad n w.val u.val=true:=by
     dsimp [w];rw[bG,qI u.val v.val,bX];x1 hs
   rw[← gP w];congr 1;funext z;s1[as,ba,c3,Equiv.coe_fn_mk,rR];have bz:(aM n w.val u.val).1=v.val:=by
     s1[aM,bx,↓reduceIte,w];rw[← qK,qM,rc]
   have bm:(⟨(aM n w.val u.val).1,eV w u⟩:Fin (4 ^ n))=v:=Fin.ext bz;rw[bm];have ab:∀ (b:Bool) (r:ℝ),(if b=true then -r else r) ^ 2=r ^ 2:=by
     intro b r;cases b <;> simp
   x1 ab _ _
 by_cases ha1:a.val=1
 . have:a=⟨1,h1⟩:=Fin.ext ha1;rw[this]
 . by_cases hs:ad n a.val 1=true
   . x1 a0 a ⟨1,h1⟩ hs
   . have ak:0 < n:=sg (fun h0=>by subst h0;norm_num at h1)
     have ax:2 ^ n < 4 ^ n:=by
       have h4:4 ^ n=2 ^ n*2 ^ n:=by rw[← mul_pow];norm_num
       have b0:2<=2 ^ n:=by
         calc 2=2 ^ 1:=by n1
           _<=2 ^ n:=rd (by d1) ak
       nlinarith
     let z0:Fin (4 ^ n):=⟨2 ^ n,ax⟩;have az:ad n 1 z0.val=true:=by
       rw[bw];have br:ai n 1 0=1:=by
         a1 Fin.ext;s1[ai,sz,rg,sr,rX]
         rw[qq (qv (by o1))]
       have bs:∀ k:Fin n,k.val ≠ 0->ai n 1 k.val=0:=by
         intro k hk;a1 Fin.ext;s1[ai,Fin.val_zero];rw[qq (qv (by o1)),qq (qv (by o1))]
       have a2:ai n (2 ^ n) 0=2:=by
         a1 Fin.ext;s1[ai,sz,rg,sr]
         have b1:2 ^ n % 2=0:=by
           rw[show 2 ^ n=2*2 ^ (n - 1) by rw[← pow_succ'];congr 1;omega];x1 rf 2 _
         rw[b1,Nat.div_self (by p1)];rfl
       rw[← qs _ _ (qk (⟨0,ak⟩:Fin n))];have bc:∑ k ∈ Finset.univ.erase (⟨0,ak⟩:Fin n),
           (if dm (ai n 1 k.val).val (ai n (2 ^ n) k.val).val=true then 1 else 0)=0:=by
         a1 qE;intro k hk
         have b2:k.val ≠ 0:=fun h=>(Finset.mem_erase.mp hk).1 (Fin.ext h);rw[bs k b2];simp[dm]
       rw[bc,sr,br,a2];decide
     by_cases hsa0:ad n a.val z0.val=true
     . x1 (a0 a z0 hsa0).trans (a0 z0 ⟨1,h1⟩ (by rw[bG];x1 az))
     . rcases gs ha a.isLt with ⟨p,hpa⟩
       by_cases hp1:ad n 1 p.val=true
       . x1 (a0 a p (by rw[bG];x1 hpa)).trans (a0 p ⟨1,h1⟩ (by rw[bG];x1 hp1))
       . let z:Fin (4 ^ n):=⟨p.val ^^^ z0.val,ay p.isLt z0.isLt⟩
         have bi:ad n a.val z.val=true:=by
           dsimp [z];rw[bn,bG n a.val p.val,hpa,Bool.eq_false_iff.mpr hsa0];rfl
         have bk:ad n 1 z.val=true:=by
           dsimp [z];rw[bn,Bool.eq_false_iff.mpr hp1,az];rfl
         x1 (a0 a z bi).trans (a0 z ⟨1,h1⟩ (by rw[bG];x1 bk))
lemma kH {n:Nat} (h1:1 < 4 ^ n) (y:Fin (4 ^ n)->ℝ) :
  ∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),(y a) ^ 2 =
   ((4 ^ n - 1:Nat):ℝ)*ac n (fun z=>(z ⟨1,h1⟩) ^ 2) y:=by
 have ax:ac n (fun z=>∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),(z a) ^ 2) y =
   ∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),(y a) ^ 2:=by
  unfold ac;have ab:∀ γ:eI n,
    ∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),(as γ.val y a) ^ 2 =
    ∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),(y a) ^ 2:=fun γ =>
   fX γ.val y
  simp_rw [ab];s1[rK,q3,nsmul_eq_mul];have hc:(Fintype.card (eI n):ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (sy (iH n));field_simp [hc]
 rw[← ax,fN];have ak:∀ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),
   ac n (fun z=>(z a) ^ 2) y=ac n (fun z=>(z ⟨1,h1⟩) ^ 2) y:=by
  intro a ha;have az:a.val ≠ 0:=fun h=>(Finset.mem_erase.mp ha).1 (Fin.ext h);x1 kI h1 a az y
 rw[qj rfl ak,rK,Finset.card_erase_of_mem (qk _),
   q3,Fintype.card_fin,nsmul_eq_mul]
def aa (n:Nat) (m:List Nat) (y:Fin (4 ^ n)->ℝ):ℝ :=
 match m with
 | []=>1
 | a :: rest=>(if h:a < 4 ^ n then y ⟨a,h⟩ else 0)*aa n rest y
lemma iF (n:Nat) (m1 m2:List Nat) (y:Fin (4 ^ n)->ℝ) :
   aa n (m1 ++ m2) y=aa n m1 y*aa n m2 y:=by
 induction m1 with
 | nil=>simp[aa]
 | cons a rest ih=>simp[aa,ih,mul_assoc]
def gC (x:Nat):List Nat->List Nat
 | []=>[x]
 | h :: t=>if x.ble h then x :: h :: t else h :: gC x t
def cw:List Nat->List Nat
 | []=>[]
 | h :: t=>gC h (cw t)
lemma iX (n x:Nat) (l:List Nat) (y:Fin (4 ^ n)->ℝ) :
   aa n (gC x l) y=aa n (x :: l) y:=by
 induction l with
 | nil=>rfl
 | cons h t ih =>
   unfold gC;split_ifs
   . rfl
   . s1[aa,ih];ring
lemma fS (n:Nat) (l:List Nat) (y:Fin (4 ^ n)->ℝ) :
   aa n (cw l) y=aa n l y:=by
 induction l with
 | nil=>rfl
 | cons h t ih =>
   s1[cw,iX,aa,ih]
def ff:List Nat->Nat
 | []=>0
 | a :: rest=>a ^^^ ff rest
lemma pB {n:Nat} {m:List Nat} (hm:∀ a ∈ m,a < 4 ^ n):ff m < 4 ^ n:=by
 induction m with
 | nil=>simp[ff]
 | cons a rest ih =>
   x1 ay (hm a (by simp)) (ih fun b hb=>hm b (qH _ hb))
lemma kJ {n:Nat} (p:Fin (4 ^ n)) (m:List Nat) (hm:∀ a ∈ m,a < 4 ^ n)
   (y:Fin (4 ^ n)->ℝ) :
   aa n m (as (e5 n p) y) =
     (if ad n p.val (ff m) then (-1:ℝ) else 1)*aa n m y:=by
 induction m with
 | nil=>simp[aa,ff,dM]
 | cons a rest ih =>
   have ha:a < 4 ^ n:=hm a (by simp);have ab:∀ b ∈ rest,b < 4 ^ n:=fun b hb=>hm b (qH _ hb);s1[aa,ha,↓reduceDIte,ih ab,ff,bn];s1[as,e5,fP,Equiv.coe_fn_mk,rR];cases ad n p.val a <;> cases ad n p.val (ff rest) <;> simp
lemma fZ {n:Nat} {m:List Nat} (hm:∀ a ∈ m,a < 4 ^ n)
  (ak:ff m ≠ 0) (y:Fin (4 ^ n)->ℝ) :
  ac n (aa n m) y=0:=by
 rcases gs ak (pB hm) with ⟨p,hp⟩;have ab:ac n (aa n m) y=-ac n (aa n m) y:=by
  conv_lhs=>rw[← lo p (aa n m) y]
  have ax:(fun z=>aa n m (as (e5 n p) z)) =
    fun z=>(-1:ℝ)*aa n m z:=by
   funext z;rw[kJ p m hm z,hp];simp
  rw[ax,eB];ring
 linarith
def qg (t:Nat):Nat:=(t % 2)+(t / 2)
def hZ (v a:Nat):Nat × Bool :=
 let vx:=v % 4;let vz:=v / 4;let ax:=a % 4;let az:=a / 4;let s:=(vx &&& az) ^^^ (vz &&& ax);let p1:=qg s;if (p1 % 2).beq 1 then
  let p3:=s &&& ((vx &&& az &&& (3 ^^^ (vz ||| ax))) ||| (vz &&& ax &&& (vx ||| az)));(a ^^^ v,((1+p1+2*qg p3) % 4).beq 2)
 else (a,false)
def qf (t:Nat):Nat:=(t % 2)+((t / 2) % 2)+(t / 4)
def bD (v a:Nat):Nat × Bool :=
 let vx:=v % 8;let vz:=v / 8;let ax:=a % 8;let az:=a / 8;let s:=(vx &&& az) ^^^ (vz &&& ax);let p1:=qf s;if (p1 % 2).beq 1 then
  let p3:=s &&& ((vx &&& az &&& (7 ^^^ (vz ||| ax))) ||| (vz &&& ax &&& (vx ||| az)));(a ^^^ v,((1+p1+2*qf p3) % 4).beq 2)
 else (a,false)
def checkActEq (n:Nat) (ab:Nat->Nat->Nat × Bool):Nat->Nat->Bool
 | _,0=>true
 | v,cnt+1 =>
   let rec goA:Nat->Nat->Bool
     | _,0=>true
     | a,ca+1 =>
       let r1:=ab v a;let r2:=aM n v a;(r1.1.beq r2.1 && (r1.2 == r2.2)) && goA (a+1) ca
   goA 0 (4 ^ n) && checkActEq n ab (v+1) cnt
lemma dz {n:Nat} {ab:Nat->Nat->Nat × Bool} {start cnt:Nat}
   (h:checkActEq n ab start cnt=true) :
   ∀ v a,start<=v->v < start+cnt->a < 4 ^ n->ab v a=aM n v a:=by
 have ak:∀ (v a0 ca:Nat),checkActEq.goA n ab v a0 ca=true ->
     ∀ a,a0<=a->a < a0+ca->ab v a=aM n v a:=by
   intro v a0 ca;induction ca generalizing a0 with
   | zero=>intro _ a h1 h2;omega
   | succ c ih =>
     intro hg a h1 h2;s1[checkActEq.goA,qr,beq_iff_eq] at hg;by_cases ha:a=a0
     . subst ha;x1 Prod.ext (rs hg.1.1) hg.1.2
     . x1 ih (a0+1) hg.2 a (by o1) (by o1)
 induction cnt generalizing start with
 | zero=>intro v a h1 h2 _;omega
 | succ c ih =>
   s1[checkActEq,qr] at h;intro v a h1 h2 ha;by_cases hv:v=start
   . subst hv;x1 ak v 0 (4 ^ n) h.1 a (qt _) (by o1)
   . x1 ih h.2 v a (by o1) (by o1) ha
theorem pX:checkActEq 2 hZ 0 16=true:=by d1
lemma gh:∀ v a,v < 16->a < 16->hZ v a=aM 2 v a :=
 fun v a hv ha=>dz pX v a (qt _) hv ha
theorem pK:checkActEq 3 bD 0 16=true:=by d1
theorem pJ:checkActEq 3 bD 16 16=true:=by d1
theorem pI:checkActEq 3 bD 32 16=true:=by d1
theorem pH:checkActEq 3 bD 48 16=true:=by d1
lemma bu:∀ v a,v < 64->a < 64->bD v a=aM 3 v a:=by
 intro v a hv ha;by_cases h1:v < 16
 . x1 dz pK v a (qt _) h1 ha
 . by_cases h2:v < 32
   . x1 dz pJ v a (by o1) h2 ha
   . by_cases h3:v < 48
     . x1 dz pI v a (by o1) h3 ha
     . x1 dz pH v a (by o1) hv ha
def cc (ab:Nat->Nat->Nat × Bool) (v:Nat):List Nat->List Nat × Bool
 | []=>([],false)
 | a :: rest =>
   let r:=ab v a;let rr:=cc ab v rest;(r.1 :: rr.1,xor r.2 rr.2)
lemma lD {n v:Nat} {ak:Nat->Nat->Nat × Bool}
   (ax:∀ u a,u < 4 ^ n->a < 4 ^ n->ak u a=aM n u a)
   (hv:v < 4 ^ n) {m:List Nat} (hm:∀ a ∈ m,a < 4 ^ n) :
   ∀ b ∈ (cc ak v m).1,b < 4 ^ n:=by
 induction m with
 | nil=>intro b hb;cases hb
 | cons a rest ih =>
   have ha:a < 4 ^ n:=hm a (by simp);have ab:∀ c ∈ rest,c < 4 ^ n:=fun c hc=>hm c (qH _ hc);intro b hb;s1[cc,List.mem_cons] at hb;rcases hb with rfl | htl
   . rw[ax v a hv ha];x1 eV ⟨v,hv⟩ ⟨a,ha⟩
   . x1 ih ab b htl
lemma jP {n v:Nat} {a2:Nat->Nat->Nat × Bool}
   (bc:∀ u a,u < 4 ^ n->a < 4 ^ n->a2 u a=aM n u a)
   (hv:v < 4 ^ n) (m:List Nat) (hm:∀ a ∈ m,a < 4 ^ n) (y:Fin (4 ^ n)->ℝ) :
   aa n m (as (ba n ⟨v,hv⟩) y) =
     (if (cc a2 v m).2 then (-1:ℝ) else 1) *
       aa n (cc a2 v m).1 y:=by
 induction m with
 | nil=>simp[aa,cc]
 | cons a rest ih =>
   have ha:a < 4 ^ n:=hm a (by simp);have ab:∀ c ∈ rest,c < 4 ^ n:=fun c hc=>hm c (qH _ hc);have ak:=bc v a hv ha;have bi:(a2 v a).1 < 4 ^ n:=by rw[ak];x1 eV ⟨v,hv⟩ ⟨a,ha⟩
   s1[aa,ha,↓reduceDIte,ih ab,cc,bi];s1[as,ba,c3,Equiv.coe_fn_mk,rR];have ax:(⟨(aM n v a).1,eV ⟨v,hv⟩ ⟨a,ha⟩⟩:Fin (4 ^ n))=⟨(a2 v a).1,bi⟩ :=
     Fin.ext (sm Prod.fst ak).symm
   have az:(aM n v a).2=(a2 v a).2:=(sm Prod.snd ak).symm;rw[ax,az];have a0:∀ (b1 b2:Bool) (x r:ℝ),
       (if b1=true then -x else x)*((if b2=true then -1 else 1)*r) =
       (if xor b1 b2=true then -1 else 1)*(x*r):=by
     intro b1 b2 x r;cases b1 <;> cases b2 <;> simp
   x1 a0 _ _ _ _
def iv (n v:Nat):Bool :=
 (((v / 2 ^ n) % 2).beq 0)
lemma jL {n v:Nat} (h1:1 < 4 ^ n) (h:iv n v=true) :
  ad n 1 v=false:=by
 have ab:0 < n:=sg (fun h0=>by subst h0;norm_num at h1)
 have a0:(v / 2 ^ n) % 2=0:=rs h;rw[bw];have ax:ai n 1 0=1:=by
  a1 Fin.ext;s1[ai,sz,rg,sr,rX]
  rw[qq (qv (by o1))]
 have az:∀ k:Fin n,k.val ≠ 0->ai n 1 k.val=0:=by
  intro k hk;a1 Fin.ext;s1[ai,Fin.val_zero];rw[qq (qv (by o1)),qq (qv (by o1))]
 rw[← qs _ _ (qk (⟨0,ab⟩:Fin n))];have ak:∑ k ∈ Finset.univ.erase (⟨0,ab⟩:Fin n),
   (if dm (ai n 1 k.val).val (ai n v k.val).val=true then 1 else 0)=0:=by
  a1 qE;intro k hk
  have a2:k.val ≠ 0:=fun hh=>(Finset.mem_erase.mp hk).1 (Fin.ext hh);rw[az k a2];simp[dm]
 rw[ak,sr,ax];have hd:(ai n v 0).val=v % 2:=by simp[ai,a0]
 rw[hd,show (1:Fin 4).val=1 from rfl];set x0:=v % 2;have bc:x0 < 2:=qp _ (by d1);interval_cases x0 <;> decide
def cb (ab:Nat->Nat->Nat × Bool) (n:Nat) (ak:Bool) :
   Nat->Nat->List Nat->Option (List Nat × Bool)
 | 0,w,m=>if w.beq 0 then some (cw m,false) else none
 | fuel+1,w,m =>
   if w.beq 0 then some (cw m,false)
   else
     let v:=w % 64;if v.blt (4 ^ n) && (!ak || iv n v) then
       let r1:=cc ab v m;match cb ab n ak fuel (w / 64) r1.1 with
       | none=>none
       | some r2=>some (r2.1,xor r1.2 r2.2)
     else none
lemma eD {n:Nat} (h1:1 < 4 ^ n) {ax:Nat->Nat->Nat × Bool}
   (az:∀ u a,u < 4 ^ n->a < 4 ^ n->ax u a=aM n u a)
   {a0:Bool} {f:(Fin (4 ^ n)->ℝ)->ℝ}
   (a2:∀ v:Fin (4 ^ n),(a0=true->ad n 1 v.val=false) ->
     ∀ z,f (as (ba n v) z)=f z)
   {fuel w:Nat} {m m':List Nat} {neg:Bool}
   (hm:∀ a ∈ m,a < 4 ^ n)
   (hw:cb ax n a0 fuel w m=some (m',neg))
   (y:Fin (4 ^ n)->ℝ) :
   ac n (fun z=>aa n m z*f z) y =
     (if neg then (-1:ℝ) else 1)*ac n (fun z=>aa n m' z*f z) y:=by
 induction fuel generalizing w m m' neg with
 | zero =>
   unfold cb at hw;by_cases hz:w.beq 0=true
   . s1[hz,↓reduceIte,qx,Prod.mk.injEq] at hw
     rcases hw with ⟨rfl,rfl⟩;have hs:(fun z=>aa n m z*f z)=fun z=>aa n (cw m) z*f z:=by
       funext z;rw[fS]
     rw[hs];simp
   . simp[hz] at hw
 | succ k ih =>
   unfold cb at hw;by_cases hz:w.beq 0=true
   . s1[hz,↓reduceIte,qx,Prod.mk.injEq] at hw
     rcases hw with ⟨rfl,rfl⟩;have hs:(fun z=>aa n m z*f z)=fun z=>aa n (cw m) z*f z:=by
       funext z;rw[fS]
     rw[hs];simp
   . s1[hz] at hw
     set v:=w % 64
     by_cases hcond:(v.blt (4 ^ n) && (!a0 || iv n v))=true
     . s1[hcond,↓reduceIte] at hw
       s1[qr,Nat.blt_eq,Bool.or_eq_true,Bool.not_eq_true'] at hcond;have hv:v < 4 ^ n:=hcond.1;have ak:a0=true->ad n 1 v=false:=by
         intro bm;rcases hcond.2 with hf | hs
         . rw[bm] at hf;cases hf
         . x1 jL h1 hs
       cases hrec:cb ax n a0 k (w / 64) (cc ax v m).1 with
       | none=>rw[hrec] at hw;cases hw
       | some r2 =>
         rw[hrec] at hw;cases hw;have ab:=lD az hv hm;have bc:=ih ab hrec;have bi:=gP (⟨v,hv⟩:Fin (4 ^ n)) (fun z=>aa n m z*f z) y;rw[← bi];have bk:(fun z=>aa n m (as (ba n ⟨v,hv⟩) z)*f (as (ba n ⟨v,hv⟩) z)) =
             fun z=>(if (cc ax v m).2 then (-1:ℝ) else 1) *
               (aa n (cc ax v m).1 z*f z):=by
           funext z;rw[jP az hv m hm z,a2 ⟨v,hv⟩ ak z];ring
         rw[bk,eB,bc];cases (cc ax v m).2 <;> cases r2.2 <;> simp
     . simp[hcond] at hw
def eR:List Nat->List Nat->Bool
 | [],[]=>true
 | a :: t1,b :: t2=>a.beq b && eR t1 t2
 | _,_=>false
lemma gl {l1 l2:List Nat} (h:eR l1 l2=true):l1=l2:=by
 induction l1 generalizing l2 with
 | nil=>cases l2 <;> simp_all [eR]
 | cons a t1 ih =>
   cases l2 with
   | nil=>simp[eR] at h
   | cons b t2 =>
     s1[eR,qr] at h;rw[rs h.1,ih h.2]
def aI (actT:Nat->Nat->Nat × Bool) (n:Nat) (fix1:Bool)
   (m0:List Nat) (neg0:Bool):List (List Nat × Bool)->List Nat->Bool
 | [],[]=>true
 | (m,neg) :: rest,w :: ws =>
   match cb actT n fix1 9 w m with
   | some (m',fl) =>
     eR m' m0 && (fl == xor neg neg0) && aI actT n fix1 m0 neg0 rest ws
   | none=>false
 | _,_=>false
def aL (n:Nat) (ab:List (List Nat × Bool)) (y:Fin (4 ^ n)->ℝ):ℝ :=
 match ab with
 | []=>0
 | (m,neg) :: rest=>(if neg then -(1:ℝ) else 1)*aa n m y+aL n rest y
lemma jR {n:Nat} (h1:1 < 4 ^ n) {a2:Nat->Nat->Nat × Bool}
   (bc:∀ u a,u < 4 ^ n->a < 4 ^ n->a2 u a=aM n u a)
   {bi:Bool} {f:(Fin (4 ^ n)->ℝ)->ℝ}
   (bk:∀ v:Fin (4 ^ n),(bi=true->ad n 1 v.val=false) ->
     ∀ z,f (as (ba n v) z)=f z)
   {m0:List Nat} {bm:Bool} {br:List (List Nat × Bool)} {ax:List Nat}
   (az:∀ p ∈ br,∀ a ∈ p.1,a < 4 ^ n)
   (bs:aI a2 n bi m0 bm br ax=true)
   (y:Fin (4 ^ n)->ℝ) :
   ac n (fun z=>aL n br z*f z) y =
     ((if bm then -(br.length:ℝ) else (br.length:ℝ))) *
       ac n (fun z=>aa n m0 z*f z) y:=by
 induction br generalizing ax with
 | nil =>
   cases ax with
   | nil=>simp[aL,ac]
   | cons _ _=>simp[aI] at bs
 | cons hd tl ih =>
   rcases hd with ⟨m,neg⟩;cases ax with
   | nil=>simp[aI] at bs
   | cons w ws =>
     unfold aI at bs;cases hw:cb a2 n bi 9 w m with
     | none=>rw[hw] at bs;simp at bs
     | some res =>
       rcases res with ⟨m',fl⟩;rw[hw] at bs;s1[qr,beq_iff_eq] at bs;have hm':m'=m0:=gl bs.1.1;have bz:fl=xor neg bm:=bs.1.2;subst hm';subst bz;have ak:∀ a ∈ m,a < 4 ^ n:=az (m,neg) (by simp);have ab:∀ p ∈ tl,∀ a ∈ p.1,a < 4 ^ n:=fun p hp=>az p (qH _ hp);have a0:(fun z=>aL n ((m,neg) :: tl) z*f z) =
           fun z=>(if neg then -(1:ℝ) else 1)*(aa n m z*f z)+aL n tl z*f z:=by
         funext z;cases neg <;> simp[aL] <;> ring
       rw[a0,fO,eB,eD h1 bc bk ak hw y,
           ih ab bs.2]
       s1[List.length_cons,Nat.cast_add,Nat.cast_one];cases neg <;> cases bm <;> simp <;> ring
end ReynoldsAndWitnesses
section WitnessStreamCheckers
def ag (n:Nat) (ab:List (List Nat × bA)) (y:Fin (4 ^ n)->ℝ):ℝ :=
 match ab with
 | []=>0
 | (m,c) :: rest=>a6 c*aa n m y+ag n rest y
def cF (ax:Nat->Nat->Nat × Bool) (n:Nat) (az:Bool)
   (nReps:Nat) (reps:IdxTree (List Nat)) (m:List Nat) (w:Nat):Option (Option (Nat × Bool)) :=
 let a0:=w % 128;let ak:=w / 128;match cb ax n az 9 ak m with
 | none=>none
 | some (m',neg) =>
   if a0.beq 0 then
     if eR m' (cw m) && neg then some none else none
   else
     let a2:=(a0 - 1) / 2;let ab:=((a0 - 1) % 2).beq 1;if a2.blt nReps && eR m' (reps.get [] a2) && (neg == ab) then
       some (some (a2,ab))
     else none
lemma gu {n:Nat} (h1:1 < 4 ^ n) {az:Nat->Nat->Nat × Bool}
   (a0:∀ u a,u < 4 ^ n->a < 4 ^ n->az u a=aM n u a)
   {a2:Bool} {f:(Fin (4 ^ n)->ℝ)->ℝ}
   (bc:∀ v:Fin (4 ^ n),(a2=true->ad n 1 v.val=false) ->
     ∀ z,f (as (ba n v) z)=f z)
   {nReps:Nat} {reps:IdxTree (List Nat)} {m:List Nat} {w:Nat}
   (hm:∀ a ∈ m,a < 4 ^ n)
   (bi:cF az n a2 nReps reps m w=some none)
   (y:Fin (4 ^ n)->ℝ) :
   ac n (fun z=>aa n m z*f z) y=0:=by
 unfold cF at bi;dsimp only at bi;cases hw:cb az n a2 9 (w / 128) m with
 | none=>rw[hw] at bi;cases bi
 | some res =>
   rcases res with ⟨m',neg⟩;rw[hw] at bi;by_cases h0:(w % 128).beq 0=true
   . s1[h0,↓reduceIte] at bi
     by_cases hc:(eR m' (cw m) && neg)=true
     . s1[qr] at hc
       have hm':m'=cw m:=gl hc.1;have ax:neg=true:=hc.2;subst hm';subst ax;have ab:=eD h1 a0 bc hm hw y;have ak:(fun z=>aa n (cw m) z*f z)=fun z=>aa n m z*f z:=by
         funext z;rw[fS]
       rw[ak] at ab;s1[↓reduceIte] at ab;linarith
     . simp[hc] at bi
   . s1[h0,qm,↓reduceIte] at bi
     split_ifs at bi
     . cases bi
lemma gv {n:Nat} (h1:1 < 4 ^ n) {ab:Nat->Nat->Nat × Bool}
   (ak:∀ u a,u < 4 ^ n->a < 4 ^ n->ab u a=aM n u a)
   {ax:Bool} {f:(Fin (4 ^ n)->ℝ)->ℝ}
   (az:∀ v:Fin (4 ^ n),(ax=true->ad n 1 v.val=false) ->
     ∀ z,f (as (ba n v) z)=f z)
   {nReps:Nat} {reps:IdxTree (List Nat)} {m:List Nat} {w oid:Nat} {neg:Bool}
   (hm:∀ a ∈ m,a < 4 ^ n)
   (a0:cF ab n ax nReps reps m w=some (some (oid,neg)))
   (y:Fin (4 ^ n)->ℝ) :
   oid < nReps /\
   ac n (fun z=>aa n m z*f z) y =
     (if neg then (-1:ℝ) else 1)*ac n (fun z=>aa n (reps.get [] oid) z*f z) y:=by
 unfold cF at a0;dsimp only at a0;cases hw:cb ab n ax 9 (w / 128) m with
 | none=>rw[hw] at a0;cases a0
 | some res =>
   rcases res with ⟨m',fl⟩;rw[hw] at a0;by_cases h0:(w % 128).beq 0=true
   . s1[h0,↓reduceIte] at a0
     split_ifs at a0
     . cases a0
   . s1[h0,qm,↓reduceIte] at a0
     split_ifs at a0 with hc
     . s1[qx,Prod.mk.injEq] at a0
       rcases a0 with ⟨hoid,hneg⟩;s1[qr,Nat.blt_eq,beq_iff_eq] at hc;rw[← hoid,← hneg];e1 ⟨hc.1.1,?_⟩;have hm':m'=reps.get [] ((w % 128 - 1) / 2):=gl hc.1.2;have bc:fl=((w % 128 - 1) % 2).beq 1:=hc.2;subst hm';subst bc;x1 eD h1 ak az hm hw y
def bS (nReps:Nat) (t:bW) (g:Nat->ℝ):ℝ :=
 ∑ oid:Fin nReps,an (t.get cN oid.val)*g oid.val
lemma dy (nReps d:Nat) (g:Nat->ℝ) :
  bS nReps (i0 d) g=0:=by
 unfold bS i0;a1 qE;intro oid _;rw[IdxTree.get_const,dO,sp]
lemma i4 {nReps d:Nat} (hd:nReps<=2 ^ d) {t:bW} (ht:t.HasDepth d)
   {oid:Nat} (ak:oid < nReps) (v:c6) (g:Nat->ℝ) :
   bS nReps (o4 t oid v) g=bS nReps t g+an v*g oid:=by
 unfold bS o4;have ab:∀ k:Fin nReps,
     an ((t.update (fun old=>fM old v) oid).get cN k.val)*g k.val =
     an (t.get cN k.val)*g k.val+(if k=⟨oid,ak⟩ then an v*g oid else 0):=by
   intro k;rw[IdxTree.get_update cN _ ht oid k.val (by o1) (by o1)];by_cases hk:k=⟨oid,ak⟩
   . subst hk;simp[eK];ring
   . have ax:k.val ≠ oid:=fun h=>hk (Fin.ext h)
     simp[hk,ax]
 simp_rw [ab];rw[qn,qL,sk (qk _)]
lemma cS {nReps d:Nat} {t1 t2:bW} (h1:t1.HasDepth d) (h2:t2.HasDepth d)
  (g:Nat->ℝ) :
  bS nReps (jJ t1 t2) g=bS nReps t1 g+bS nReps t2 g:=by
 unfold bS jJ;rw[← qn];a1 qj rfl;intro k _;rw[IdxTree.get_zipWith cN fM h1 h2 k.val,eK];ring
def ga:Option bW->Option bW->Option bW
 | some t1,some t2=>some (jJ t1 t2)
 | _,_=>none
def c7 (ax:Nat->Nat->Nat × Bool) (n nReps:Nat)
   (U Y:IdxTree (List (Nat × bA))) (V2 reps:IdxTree (List Nat))
   (i:Nat):Nat->Nat->List Nat->Option (bW × List Nat)
 | _,0,wits=>some (i0 6,wits)
 | j,cnt+1,wits =>
   let c:=aj U Y i j;if gN c then
     c7 ax n nReps U Y V2 reps i (j+1) cnt wits
   else
     match wits with
     | []=>none
     | w :: ws =>
       let m:=V2.get [] i ++ V2.get [] j;match cF ax n true nReps reps m w,
             c7 ax n nReps U Y V2 reps i (j+1) cnt ws with
       | some none,some (t,rem)=>some (t,rem)
       | some (some (oid,neg)),some (t,rem) =>
         let ak:=if i.beq j then c else am 2 c
         let ab:=if neg then lm ak else ak
         some (o4 t oid ab,rem)
       | _,_=>none
def cC (ab:Nat->Nat->Nat × Bool) (n nReps:Nat)
   (U Y:IdxTree (List (Nat × bA))) (V2 reps:IdxTree (List Nat))
   (i:Nat):Nat->Nat->Nat->List Nat->Option (bW × List Nat)
 | 0,j0,cnt,wits=>c7 ab n nReps U Y V2 reps i j0 cnt wits
 | d+1,j0,cnt,wits =>
   let ak:=8*2 ^ d;if cnt.ble ak then
     cC ab n nReps U Y V2 reps i d j0 cnt wits
   else
     match cC ab n nReps U Y V2 reps i d j0 ak wits with
     | none=>none
     | some (t1,rem1) =>
       match cC ab n nReps U Y V2 reps i d (j0+ak) (cnt - ak) rem1 with
       | none=>none
       | some (t2,rem2)=>some (jJ t1 t2,rem2)
def jn (ab:Nat->Nat->Nat × Bool) (n nReps r:Nat)
   (U Y:IdxTree (List (Nat × bA))) (V2 reps:IdxTree (List Nat))
   (i:Nat) (ak:List Nat):Option bW :=
 match cC ab n nReps U Y V2 reps i 4 i (r - i) ak with
 | some (t,_)=>some t
 | none=>none
lemma jm {n nReps:Nat} (h1:1 < 4 ^ n) (hnR:nReps<=64)
   {a2:Nat->Nat->Nat × Bool}
   (bc:∀ u a,u < 4 ^ n->a < 4 ^ n->a2 u a=aM n u a)
   {f:(Fin (4 ^ n)->ℝ)->ℝ}
   (bi:∀ v:Fin (4 ^ n),ad n 1 v.val=false->∀ z,f (as (ba n v) z)=f z)
   {U Y:IdxTree (List (Nat × bA))} {V2 reps:IdxTree (List Nat)}
   (hV2:∀ k,∀ a ∈ V2.get [] k,a < 4 ^ n)
   {i j0 cnt:Nat} {wits rem:List Nat} {t:bW}
   (bk:c7 a2 n nReps U Y V2 reps i j0 cnt wits=some (t,rem))
   (y:Fin (4 ^ n)->ℝ) :
   t.HasDepth 6 /\
   (∑ j ∈ Finset.Ico j0 (j0+cnt),
     (if i=j then (1:ℝ) else 2)*an (aj U Y i j) *
       ac n (fun z=>(aa n (V2.get [] i) z*aa n (V2.get [] j) z)*f z) y) =
     bS nReps t (fun oid=>ac n (fun z=>aa n (reps.get [] oid) z*f z) y):=by
 have bi':∀ v:Fin (4 ^ n),(true=true->ad n 1 v.val=false) ->
     ∀ z,f (as (ba n v) z)=f z:=fun v hv=>bi v (hv rfl)
 induction cnt generalizing j0 wits rem t with
 | zero =>
   s1[c7,qx,Prod.mk.injEq] at bk;rcases bk with ⟨rfl,rfl⟩;e1 ⟨IdxTree.const_hasDepth _ 6,?_⟩;simp[dy]
 | succ c ih =>
   have a0:Finset.Ico j0 (j0+(c+1))=insert j0 (Finset.Ico (j0+1) (j0+1+c)):=by
     ext x;s1[Finset.mem_Ico,Finset.mem_insert];omega
   rw[a0,Finset.sum_insert (by simp)];unfold c7 at bk;by_cases hz:gN (aj U Y i j0)=true
   . s1[hz,↓reduceIte] at bk
     rcases ih bk with ⟨hd,hsum⟩;e1 ⟨hd,?_⟩;rw[iy hz,so,sp,st,hsum]
   . s1[hz,qm,↓reduceIte] at bk
     cases wits with
     | nil=>cases bk
     | cons w ws =>
       dsimp only at bk;have az:∀ a ∈ V2.get [] i ++ V2.get [] j0,a < 4 ^ n:=fun a ha=>by
         rcases List.mem_append.mp ha with h | h
         . x1 hV2 i a h
         . x1 hV2 j0 a h
       have ab:(fun z=>(aa n (V2.get [] i) z*aa n (V2.get [] j0) z)*f z) =
           fun z=>aa n (V2.get [] i ++ V2.get [] j0) z*f z:=by
         funext z;rw[iF]
       cases hw:cF a2 n true nReps reps (V2.get [] i ++ V2.get [] j0) w with
       | none=>rw[hw] at bk;cases bk
       | some orep =>
         cases hrec:c7 a2 n nReps U Y V2 reps i (j0+1) c ws with
         | none=>rw[hw,hrec] at bk;cases orep <;> cases bk
         | some rpair =>
           rcases rpair with ⟨t',rem'⟩;rcases ih hrec with ⟨hd',hsum'⟩;cases orep with
           | none =>
             rw[hw,hrec] at bk;s1[qx,Prod.mk.injEq] at bk;rcases bk with ⟨rfl,rfl⟩;e1 ⟨hd',?_⟩;rw[ab,gu h1 bc bi' az hw y,so,st,hsum']
           | some pair =>
             rcases pair with ⟨oid,neg⟩;rw[hw,hrec] at bk;s1[qx,Prod.mk.injEq] at bk;rcases bk with ⟨rfl,rfl⟩;rcases gv h1 bc bi' az hw y with ⟨hoid,hrep⟩;e1 ⟨IdxTree.update_hasDepth _ hd' oid,?_⟩;rw[i4 (show nReps<=2 ^ 6 by o1) hd' hoid _ _,← hsum',ab,hrep]
             have ak:an (if i.beq j0 then aj U Y i j0 else am 2 (aj U Y i j0)) =
                 (if i=j0 then (1:ℝ) else 2)*an (aj U Y i j0):=by
               by_cases hij:i=j0
               . subst hij;simp
               . have hb:i.beq j0=false:=by cases h:i.beq j0;rfl;exfalso;x1 hij (Nat.beq_eq.mp h)
                 simp[hij,hb,eP]
             cases neg <;> s1[qm,↓reduceIte,jg,ak] <;> ring
lemma jl {n nReps:Nat} (h1:1 < 4 ^ n) (hnR:nReps<=64)
   {ak:Nat->Nat->Nat × Bool}
   (ax:∀ u a,u < 4 ^ n->a < 4 ^ n->ak u a=aM n u a)
   {f:(Fin (4 ^ n)->ℝ)->ℝ}
   (az:∀ v:Fin (4 ^ n),ad n 1 v.val=false->∀ z,f (as (ba n v) z)=f z)
   {U Y:IdxTree (List (Nat × bA))} {V2 reps:IdxTree (List Nat)}
   (hV2:∀ k,∀ a ∈ V2.get [] k,a < 4 ^ n)
   {i d j0 cnt:Nat} {wits rem:List Nat} {t:bW}
   (a0:cC ak n nReps U Y V2 reps i d j0 cnt wits=some (t,rem))
   (y:Fin (4 ^ n)->ℝ) :
   t.HasDepth 6 /\
   (∑ j ∈ Finset.Ico j0 (j0+cnt),
     (if i=j then (1:ℝ) else 2)*an (aj U Y i j) *
       ac n (fun z=>(aa n (V2.get [] i) z*aa n (V2.get [] j) z)*f z) y) =
     bS nReps t (fun oid=>ac n (fun z=>aa n (reps.get [] oid) z*f z) y):=by
 induction d generalizing j0 cnt wits rem t with
 | zero=>x1 jm h1 hnR ax az hV2 a0 y
 | succ d ih =>
   unfold cC at a0;dsimp only at a0;by_cases hle:cnt<=8*2 ^ d
   . have ab:cnt.ble (8*2 ^ d)=true:=Nat.ble_eq.mpr hle
     s1[ab,↓reduceIte] at a0;x1 ih a0
   . have ab:cnt.ble (8*2 ^ d)=false:=by
       cases h:cnt.ble (8*2 ^ d);rfl;exfalso;x1 hle (Nat.ble_eq.mp h)
     s1[ab,qm,↓reduceIte] at a0;cases h1':cC ak n nReps U Y V2 reps i d j0 (8*2 ^ d) wits with
     | none=>rw[h1'] at a0;cases a0
     | some p1 =>
       rcases p1 with ⟨t1,rem1⟩;rw[h1'] at a0;dsimp only at a0;cases h2':cC ak n nReps U Y V2 reps i d (j0+8*2 ^ d) (cnt - 8*2 ^ d) rem1 with
       | none=>rw[h2'] at a0;cases a0
       | some p2 =>
         rcases p2 with ⟨t2,rem2⟩;rw[h2'] at a0;dsimp only at a0;s1[qx,Prod.mk.injEq] at a0;rcases a0 with ⟨rfl,rfl⟩;rcases ih h1' with ⟨hd1,hs1⟩;rcases ih h2' with ⟨hd2,hs2⟩;e1 ⟨IdxTree.zipWith_hasDepth _ hd1 hd2,?_⟩;rw[cS hd1 hd2,← hs1,← hs2];have ha:j0<=j0+8*2 ^ d:=Nat.le_add_right _ _
         have hb:j0+8*2 ^ d<=j0+cnt:=by o1
         have hc:j0+8*2 ^ d+(cnt - 8*2 ^ d)=j0+cnt:=by o1
         rw[hc,Finset.sum_Ico_consecutive _ ha hb]
def aw (actT:Nat->Nat->Nat × Bool) (n nReps r:Nat)
   (U Y:IdxTree (List (Nat × bA))) (V2 reps:IdxTree (List Nat)) :
   ChunkTree (Nat × List Nat)->Option bW
 | .leaf rows =>
   let rec go:List (Nat × List Nat)->Option bW
     | []=>some (i0 6)
     | (i,wits) :: rest=>ga (jn actT n nReps r U Y V2 reps i wits) (go rest)
   go rows
 | .br l r_tr =>
   ga (aw actT n nReps r U Y V2 reps l)
            (aw actT n nReps r U Y V2 reps r_tr)
lemma iE {n nReps r:Nat} (h1:1 < 4 ^ n) (hnR:nReps<=64)
   {ab:Nat->Nat->Nat × Bool}
   (ak:∀ u a,u < 4 ^ n->a < 4 ^ n->ab u a=aM n u a)
   {f:(Fin (4 ^ n)->ℝ)->ℝ}
   (ax:∀ v:Fin (4 ^ n),ad n 1 v.val=false->∀ z,f (as (ba n v) z)=f z)
   {U Y:IdxTree (List (Nat × bA))} {V2 reps:IdxTree (List Nat)}
   (hV2:∀ k,∀ a ∈ V2.get [] k,a < 4 ^ n)
   {az:ChunkTree (Nat × List Nat)} {t:bW}
   (a0:aw ab n nReps r U Y V2 reps az=some t)
   (y:Fin (4 ^ n)->ℝ) :
   t.HasDepth 6 /\
   (az.toList.map fun p =>
     ∑ j ∈ Finset.Ico p.1 (p.1+(r - p.1)),
       (if p.1=j then (1:ℝ) else 2)*an (aj U Y p.1 j) *
         ac n (fun z=>(aa n (V2.get [] p.1) z*aa n (V2.get [] j) z)*f z) y).sum =
     bS nReps t (fun oid=>ac n (fun z=>aa n (reps.get [] oid) z*f z) y):=by
 induction az generalizing t with
 | leaf rows =>
   s1[ChunkTree.toList,aw] at a0 ⊢;induction rows generalizing t with
   | nil =>
     s1[aw.go,qx] at a0;subst a0;x1 ⟨IdxTree.const_hasDepth _ 6,by simp[dy]⟩
   | cons hd tl ih =>
     rcases hd with ⟨i,wits⟩;s1[aw.go,qV,rj] at a0 ⊢;cases hrow:jn ab n nReps r U Y V2 reps i wits with
     | none=>rw[hrow] at a0;cases a0
     | some t1 =>
       cases hrest:aw.go ab n nReps r U Y V2 reps tl with
       | none=>rw[hrow,hrest] at a0;cases a0
       | some t2 =>
         rw[hrow,hrest] at a0;s1[ga,qx] at a0;subst a0;unfold jn at hrow;cases haux:cC ab n nReps U Y V2 reps i 4 i (r - i) wits with
         | none=>rw[haux] at hrow;cases hrow
         | some rp =>
           rcases rp with ⟨t1',rem'⟩;rw[haux] at hrow;s1[qx] at hrow;subst hrow;rcases jl h1 hnR ak ax hV2 haux y with ⟨hd1,hs1⟩;rcases ih hrest with ⟨hd2,hs2⟩;x1 ⟨IdxTree.zipWith_hasDepth _ hd1 hd2,by rw[cS hd1 hd2,hs1,hs2]⟩
 | br l r_tr ihl ihr =>
   s1[ChunkTree.toList,rb,List.sum_append,aw] at a0 ⊢;cases hl:aw ab n nReps r U Y V2 reps l with
   | none=>rw[hl] at a0;cases a0
   | some t1 =>
     cases hr:aw ab n nReps r U Y V2 reps r_tr with
     | none=>rw[hl,hr] at a0;cases a0
     | some t2 =>
       rw[hl,hr] at a0;s1[ga,qx] at a0;subst a0;rcases ihl hl with ⟨hd1,hs1⟩;rcases ihr hr with ⟨hd2,hs2⟩;x1 ⟨IdxTree.zipWith_hasDepth _ hd1 hd2,by rw[cS hd1 hd2,hs1,hs2]⟩
lemma bl {n nReps r:Nat}
   {U Y:IdxTree (List (Nat × bA))} {V2 reps:IdxTree (List Nat)}
   {f:(Fin (4 ^ n)->ℝ)->ℝ}
   {rowIdxLists:List (List Nat)} {expChunks:List (List bA)}
   (az:rowIdxLists.flatten=List.range r)
   (br:rowIdxLists.length=expChunks.length)
   (ax:∀ (k:Nat) (hk:k < rowIdxLists.length),
     ∀ y:Fin (4 ^ n)->ℝ,
       ((rowIdxLists[k]'hk).map fun i =>
         ∑ j ∈ Finset.Ico i (i+(r - i)),
           (if i=j then (1:ℝ) else 2)*an (aj U Y i j) *
             ac n (fun z=>(aa n (V2.get [] i) z*aa n (V2.get [] j) z)*f z) y).sum =
         ∑ oid:Fin nReps,
           (match (expChunks[k]'(by o1))[oid.val]? with | some s=>a6 s | none=>0) *
             ac n (fun z=>aa n (reps.get [] oid.val) z*f z) y)
   (y:Fin (4 ^ n)->ℝ) :
   ac n (fun z =>
     (∑ i:Fin r,∑ j:Fin r,
       if i.val<=j.val then
         (if i=j then (1:ℝ) else 2)*an (aj U Y i.val j.val) *
           (aa n (V2.get [] i.val) z*aa n (V2.get [] j.val) z)
       else 0)*f z) y =
     ∑ oid:Fin nReps,
       (∑ k:Fin expChunks.length,
         match (expChunks[k.val]'k.isLt)[oid.val]? with | some s=>a6 s | none=>0) *
         ac n (fun z=>aa n (reps.get [] oid.val) z*f z) y:=by
 let rowFn (i:Nat):ℝ :=
   ∑ j ∈ Finset.Ico i (i+(r - i)),
     (if i=j then (1:ℝ) else 2)*an (aj U Y i j) *
       ac n (fun z=>(aa n (V2.get [] i) z*aa n (V2.get [] j) z)*f z) y
 have a2:ac n (fun z =>
     (∑ i:Fin r,∑ j:Fin r,
       if i.val<=j.val then
         (if i=j then (1:ℝ) else 2)*an (aj U Y i.val j.val) *
           (aa n (V2.get [] i.val) z*aa n (V2.get [] j.val) z)
       else 0)*f z) y=((List.range r).map rowFn).sum:=by
   have bc:(fun z =>
       (∑ i:Fin r,∑ j:Fin r,
         if i.val<=j.val then
           (if i=j then (1:ℝ) else 2)*an (aj U Y i.val j.val) *
             (aa n (V2.get [] i.val) z*aa n (V2.get [] j.val) z)
         else 0)*f z) =
       fun z=>∑ i:Fin r,∑ j:Fin r,
         if i.val<=j.val then
           ((if i=j then (1:ℝ) else 2)*an (aj U Y i.val j.val)) *
             ((aa n (V2.get [] i.val) z*aa n (V2.get [] j.val) z)*f z)
         else 0:=by
     funext z;rw[qz];a1 qj rfl;intro i _;rw[qz];a1 qj rfl;intro j _;split_ifs <;> ring
   rw[bc,fN];have bi:∀ i:Fin r,
       ac n (fun z=>∑ j:Fin r,
         if i.val<=j.val then
           ((if i=j then (1:ℝ) else 2)*an (aj U Y i.val j.val)) *
             ((aa n (V2.get [] i.val) z*aa n (V2.get [] j.val) z)*f z)
         else 0) y=rowFn i.val:=by
     intro i;rw[fN];have a0:∀ j:Fin r,
         ac n (fun z=>if i.val<=j.val then
           ((if i=j then (1:ℝ) else 2)*an (aj U Y i.val j.val)) *
             ((aa n (V2.get [] i.val) z*aa n (V2.get [] j.val) z)*f z)
         else 0) y =
         if i.val<=j.val then
           (if i.val=j.val then (1:ℝ) else 2)*an (aj U Y i.val j.val) *
             ac n (fun z=>(aa n (V2.get [] i.val) z*aa n (V2.get [] j.val) z)*f z) y
         else 0:=by
       intro j;by_cases hle:i.val<=j.val
       . s1[sk hle]
         rw[eB];have bk:i=j ↔ i.val=j.val:=Fin.ext_iff;simp[bk]
       . s1[sl hle];x1 gO n 0 y
     simp_rw [a0];rw[qD (fun j=>if i.val<=j then
           (if i.val=j then (1:ℝ) else 2)*an (aj U Y i.val j) *
             ac n (fun z=>(aa n (V2.get [] i.val) z*aa n (V2.get [] j) z)*f z) y
         else 0) r]
     dsimp only [rowFn];have bm:Finset.Ico i.val (i.val+(r - i.val))=(Finset.range r).filter (fun j=>i.val<=j):=by
       ext j;s1[Finset.mem_Ico,q8,Finset.mem_range];omega
     rw[bm,rF]
   simp_rw [bi];rw[qD rowFn r,← qU rowFn (qX)];congr 1;ext x;simp
 rw[a2,← az,List.map_flatten,List.sum_flatten,q4];have ab:(rowIdxLists.map (List.sum ∘ List.map rowFn)).sum =
     ∑ k:Fin rowIdxLists.length,((rowIdxLists[k.val]'k.isLt).map rowFn).sum:=by
   have bs:rowIdxLists.map (List.sum ∘ List.map rowFn) =
       List.ofFn (fun k:Fin rowIdxLists.length=>((rowIdxLists[k.val]'k.isLt).map rowFn).sum):=by
     a1 rm <;> simp
   rw[bs,List.sum_ofFn]
 rw[ab];have ak:(∑ k:Fin rowIdxLists.length,((rowIdxLists[k.val]'k.isLt).map rowFn).sum) =
     ∑ k:Fin expChunks.length,
       ∑ oid:Fin nReps,
         (match (expChunks[k.val]'k.isLt)[oid.val]? with | some s=>a6 s | none=>0) *
           ac n (fun z=>aa n (reps.get [] oid.val) z*f z) y:=by
   e1 rH (fun k _=>⟨k.val,by o1⟩) (fun _ _=>qk _)
     (fun a₁ _ a₂ _ h=>Fin.ext (sm (Fin.val (n:=expChunks.length)) h))
     (fun b _=>⟨⟨b.val,by o1⟩,qk _,Fin.ext rfl⟩) ?_
   intro k _;x1 ax k.val k.isLt y
 rw[ak,qJ];a1 qj rfl;intro oid _;rw[← qz]
def cR (a0:Nat->Nat->Nat × Bool) (n nReps:Nat)
   (reps:IdxTree (List Nat)) (az:List Nat) (ab:c6) :
   Nat->List (List Nat × bA)->List Nat->Option (bW × List (List Nat × bA) × List Nat)
 | 0,terms,wits=>some (i0 6,terms,wits)
 | _,[],wits=>some (i0 6,[],wits)
 | k+1,(mp,cp) :: rest,wits =>
   let ak:=f9 cp ab;let m:=az ++ mp;if gN ak || !(ff m).beq 0 then
     cR a0 n nReps reps az ab k rest wits
   else
     match wits with
     | []=>none
     | w :: ws =>
       match cF a0 n false nReps reps m w,
             cR a0 n nReps reps az ab k rest ws with
       | some none,some (t,rT,rW)=>some (t,rT,rW)
       | some (some (oid,neg)),some (t,rT,rW) =>
         let ax:=if neg then lm ak else ak
         some (o4 t oid ax,rT,rW)
       | _,_=>none
def c4 (actT:Nat->Nat->Nat × Bool) (n nReps:Nat)
   (reps:IdxTree (List Nat)) (baseM:List Nat) (baseCoeff:c6) :
   Nat->List (List Nat × bA)->List Nat->Option (bW × List (List Nat × bA) × List Nat)
 | 0,terms,wits=>cR actT n nReps reps baseM baseCoeff 8 terms wits
 | d+1,terms,wits =>
   match c4 actT n nReps reps baseM baseCoeff d terms wits with
   | none=>none
   | some (t1,[],rW1)=>some (t1,[],rW1)
   | some (t1,rT1,rW1) =>
     match c4 actT n nReps reps baseM baseCoeff d rT1 rW1 with
     | none=>none
     | some (t2,rT2,rW2)=>some (jJ t1 t2,rT2,rW2)
def fT (az:Nat->Nat->Nat × Bool) (n nReps:Nat)
   (reps:IdxTree (List Nat)) (ak:List Nat) (ab:c6)
   (ax:List (List Nat × bA)) (a0:List Nat):Option bW :=
 match c4 az n nReps reps ak ab 6 ax a0 with
 | some (t,[],_)=>some t
 | _=>none
lemma jo {n nReps:Nat} (h1:1 < 4 ^ n) (hnR:nReps<=64)
   {bk:Nat->Nat->Nat × Bool}
   (bm:∀ u a,u < 4 ^ n->a < 4 ^ n->bk u a=aM n u a)
   {reps:IdxTree (List Nat)} {bc:List Nat} {ak:c6}
   (bi:∀ a ∈ bc,a < 4 ^ n)
   {k:Nat} {terms rT:List (List Nat × bA)} (az:∀ p ∈ terms,∀ a ∈ p.1,a < 4 ^ n)
   {wits rW:List Nat} {t:bW}
   (br:cR bk n nReps reps bc ak k terms wits=some (t,rT,rW))
   (y:Fin (4 ^ n)->ℝ) :
   t.HasDepth 6/\(∀ p ∈ rT,∀ a ∈ p.1,a < 4 ^ n) /\
   an ak*ac n (fun z=>aa n bc z*ag n terms z) y =
     bS nReps t (fun oid=>ac n (aa n (reps.get [] oid)) y) +
     an ak*ac n (fun z=>aa n bc z*ag n rT z) y:=by
 have a0:∀ v:Fin (4 ^ n),(false=true->ad n 1 v.val=false) ->
     ∀ z:Fin (4 ^ n)->ℝ,(1:ℝ)=1:=fun _ _ _=>rfl
 induction k generalizing terms rT wits rW t with
 | zero =>
   s1[cR,qx,Prod.mk.injEq] at br;rcases br with ⟨rfl,rfl,rfl⟩;x1 ⟨IdxTree.const_hasDepth _ 6,az,by simp[dy]⟩
 | succ k ih =>
   cases terms with
   | nil =>
     s1[cR,qx,Prod.mk.injEq] at br;rcases br with ⟨rfl,rfl,rfl⟩;x1 ⟨IdxTree.const_hasDepth _ 6,az,by simp[ag,ac,dy]⟩
   | cons hd tl =>
     rcases hd with ⟨mp,cp⟩;have bs:∀ a ∈ mp,a < 4 ^ n:=az (mp,cp) (by simp);have bx:∀ p ∈ tl,∀ a ∈ p.1,a < 4 ^ n:=fun p hp=>az p (qH _ hp);have a2:∀ a ∈ bc ++ mp,a < 4 ^ n:=fun a ha=>by
       rcases List.mem_append.mp ha with h | h
       . x1 bi a h
       . x1 bs a h
     have ax:an ak*ac n (fun z=>aa n bc z*ag n ((mp,cp) :: tl) z) y =
         an (f9 cp ak)*ac n (fun z=>aa n (bc ++ mp) z*1) y +
         an ak*ac n (fun z=>aa n bc z*ag n tl z) y:=by
       have bz:(fun z=>aa n bc z*ag n ((mp,cp) :: tl) z) =
           fun z=>a6 cp*(aa n (bc ++ mp) z*1)+aa n bc z*ag n tl z:=by
         funext z;s1[ag,iF,su];ring
       rw[bz,fO,eB,l4];ring
     rw[ax];unfold cR at br;by_cases hskip:(gN (f9 cp ak) || !(ff (bc ++ mp)).beq 0)=true
     . s1[hskip,↓reduceIte] at br
       rcases ih bx br with ⟨hd',hrT,hsum'⟩;e1 ⟨hd',hrT,?_⟩;s1[Bool.or_eq_true,Bool.not_eq_true'] at hskip;rcases hskip with hz | hxor
       . rw[iy hz,sp,st,hsum']
       . have b0:ff (bc ++ mp) ≠ 0:=fun h0=>by
           have:(ff (bc ++ mp)).beq 0=true:=Nat.beq_eq.mpr h0
           rw[this] at hxor;cases hxor
         have ab:(fun z=>aa n (bc ++ mp) z*(1:ℝ))=aa n (bc ++ mp):=by
           funext z;ring
         rw[ab,fZ a2 b0 y,so,st,hsum']
     . s1[hskip,qm,↓reduceIte] at br
       cases wits with
       | nil=>cases br
       | cons w ws =>
         dsimp only at br;cases hw:cF bk n false nReps reps (bc ++ mp) w with
         | none=>rw[hw] at br;cases br
         | some orep =>
           cases hrec:cR bk n nReps reps bc ak k tl ws with
           | none=>rw[hw,hrec] at br;cases orep <;> cases br
           | some rtrip =>
             rcases rtrip with ⟨t',rT',rW'⟩;rcases ih bx hrec with ⟨hd',hrT,hsum'⟩;cases orep with
             | none =>
               rw[hw,hrec] at br;s1[qx,Prod.mk.injEq] at br;rcases br with ⟨rfl,rfl,rfl⟩;e1 ⟨hd',hrT,?_⟩;rw[gu (f:=fun _=>(1:ℝ)) h1 bm a0 a2 hw y,so,st,hsum']
             | some pair =>
               rcases pair with ⟨oid,neg⟩;rw[hw,hrec] at br;s1[qx,Prod.mk.injEq] at br;rcases br with ⟨rfl,rfl,rfl⟩;rcases gv (f:=fun _=>(1:ℝ)) h1 bm a0 a2 hw y with ⟨hoid,hrep⟩;e1 ⟨IdxTree.update_hasDepth _ hd' oid,hrT,?_⟩;rw[i4 (show nReps<=2 ^ 6 by o1) hd' hoid _ _,hsum',hrep]
               have ab:(fun z=>aa n (reps.get [] oid) z*(1:ℝ))=aa n (reps.get [] oid):=by
                 funext z;ring
               rw[ab];cases neg <;> s1[qm,↓reduceIte,jg] <;> ring
lemma jQ {n nReps:Nat} (h1:1 < 4 ^ n) (hnR:nReps<=64)
   {a0:Nat->Nat->Nat × Bool}
   (a2:∀ u a,u < 4 ^ n->a < 4 ^ n->a0 u a=aM n u a)
   {reps:IdxTree (List Nat)} {ax:List Nat} {ab:c6}
   (az:∀ a ∈ ax,a < 4 ^ n)
   {d:Nat} {terms rT:List (List Nat × bA)} (ak:∀ p ∈ terms,∀ a ∈ p.1,a < 4 ^ n)
   {wits rW:List Nat} {t:bW}
   (bc:c4 a0 n nReps reps ax ab d terms wits=some (t,rT,rW))
   (y:Fin (4 ^ n)->ℝ) :
   t.HasDepth 6/\(∀ p ∈ rT,∀ a ∈ p.1,a < 4 ^ n) /\
   an ab*ac n (fun z=>aa n ax z*ag n terms z) y =
     bS nReps t (fun oid=>ac n (aa n (reps.get [] oid)) y) +
     an ab*ac n (fun z=>aa n ax z*ag n rT z) y:=by
 induction d generalizing terms rT wits rW t with
 | zero=>x1 jo h1 hnR a2 az ak bc y
 | succ d ih =>
   unfold c4 at bc;cases h1b:c4 a0 n nReps reps ax ab d terms wits with
   | none=>rw[h1b] at bc;cases bc
   | some trip1 =>
     rcases trip1 with ⟨t1,rT1,rW1⟩;rcases ih ak h1b with ⟨hd1,hrT1,hs1⟩;cases rT1 with
     | nil =>
       rw[h1b] at bc;s1[qx,Prod.mk.injEq] at bc;rcases bc with ⟨rfl,rfl,rfl⟩;x1 ⟨hd1,hrT1,hs1⟩
     | cons hd tl =>
       rw[h1b] at bc;dsimp only at bc;cases h2b:c4 a0 n nReps reps ax ab d (hd :: tl) rW1 with
       | none=>rw[h2b] at bc;cases bc
       | some trip2 =>
         rcases trip2 with ⟨t2,rT2,rW2⟩;rw[h2b] at bc;s1[qx,Prod.mk.injEq] at bc;rcases bc with ⟨rfl,rfl,rfl⟩;rcases ih hrT1 h2b with ⟨hd2,hrT2,hs2⟩;e1 ⟨IdxTree.zipWith_hasDepth _ hd1 hd2,hrT2,?_⟩;rw[hs1,hs2,cS hd1 hd2];ring
lemma jp {n nReps:Nat} (h1:1 < 4 ^ n) (hnR:nReps<=64)
   {a2:Nat->Nat->Nat × Bool}
   (bc:∀ u a,u < 4 ^ n->a < 4 ^ n->a2 u a=aM n u a)
   {reps:IdxTree (List Nat)} {ax:List Nat} {ab:c6}
   (az:∀ a ∈ ax,a < 4 ^ n)
   {a0:List (List Nat × bA)} (ak:∀ p ∈ a0,∀ a ∈ p.1,a < 4 ^ n)
   {bi:List Nat} {t:bW}
   (bk:fT a2 n nReps reps ax ab a0 bi=some t)
   (y:Fin (4 ^ n)->ℝ) :
   t.HasDepth 6 /\
   an ab*ac n (fun z=>aa n ax z*ag n a0 z) y =
     bS nReps t (fun oid=>ac n (aa n (reps.get [] oid)) y):=by
 unfold fT at bk;cases hb:c4 a2 n nReps reps ax ab 6 a0 bi with
 | none=>rw[hb] at bk;cases bk
 | some trip =>
   rcases trip with ⟨t',rT,rW⟩;cases rT with
   | cons _ _=>rw[hb] at bk;cases bk
   | nil =>
     rw[hb] at bk;s1[qx] at bk;subst bk;rcases jQ h1 hnR bc az ak hb y with ⟨hd,_,hs⟩;e1 ⟨hd,?_⟩;rw[hs];simp[ag,ac]
def aZ (actT:Nat->Nat->Nat × Bool) (n nReps:Nat)
   (reps:IdxTree (List Nat)) :
   ChunkTree (List Nat × c6 × List (List Nat × bA) × List Nat)->Option bW
 | .leaf items =>
   let rec go:List (List Nat × c6 × List (List Nat × bA) × List Nat)->Option bW
     | []=>some (i0 6)
     | (bm,bc,ts,ws) :: rest =>
       ga (fT actT n nReps reps bm bc ts ws) (go rest)
   go items
 | .br l r_tr =>
   ga (aZ actT n nReps reps l) (aZ actT n nReps reps r_tr)
lemma i9 {n nReps:Nat} (h1:1 < 4 ^ n) (hnR:nReps<=64)
   {az:Nat->Nat->Nat × Bool}
   (a0:∀ u a,u < 4 ^ n->a < 4 ^ n->az u a=aM n u a)
   {reps:IdxTree (List Nat)}
   {a2:ChunkTree (List Nat × c6 × List (List Nat × bA) × List Nat)}
   (ab:∀ it ∈ a2.toList,(∀ a ∈ it.1,a < 4 ^ n)/\(∀ p ∈ it.2.2.1,∀ a ∈ p.1,a < 4 ^ n))
   {t:bW}
   (bi:aZ az n nReps reps a2=some t)
   (y:Fin (4 ^ n)->ℝ) :
   t.HasDepth 6 /\
   (a2.toList.map fun it =>
     an it.2.1*ac n (fun z=>aa n it.1 z*ag n it.2.2.1 z) y).sum =
     bS nReps t (fun oid=>ac n (aa n (reps.get [] oid)) y):=by
 induction a2 generalizing t with
 | leaf items =>
   s1[ChunkTree.toList,aZ] at bi ab ⊢;induction items generalizing t with
   | nil =>
     s1[aZ.go,qx] at bi;subst bi;x1 ⟨IdxTree.const_hasDepth _ 6,by simp[dy]⟩
   | cons hd tl ih =>
     rcases hd with ⟨bm,bc,ts,ws⟩;s1[aZ.go,qV,rj] at bi ⊢;cases h1t:fT az n nReps reps bm bc ts ws with
     | none=>rw[h1t] at bi;cases bi
     | some t1 =>
       cases h2t:aZ.go az n nReps reps tl with
       | none=>rw[h1t,h2t] at bi;cases bi
       | some t2 =>
         rw[h1t,h2t] at bi;s1[ga,qx] at bi;subst bi;have ak:=ab (bm,bc,ts,ws) (by simp);have ax:∀ it ∈ tl,(∀ a ∈ it.1,a < 4 ^ n)/\(∀ p ∈ it.2.2.1,∀ a ∈ p.1,a < 4 ^ n) :=
           fun it hit=>ab it (qH _ hit)
         rcases jp h1 hnR a0 ak.1 ak.2 h1t y with ⟨hd1,hs1⟩;rcases ih ax h2t with ⟨hd2,hs2⟩;x1 ⟨IdxTree.zipWith_hasDepth _ hd1 hd2,by rw[cS hd1 hd2,hs1,hs2]⟩
 | br l r_tr ihl ihr =>
   s1[ChunkTree.toList,rb,List.sum_append,aZ] at bi ab ⊢;cases hl:aZ az n nReps reps l with
   | none=>rw[hl] at bi;cases bi
   | some t1 =>
     cases hr:aZ az n nReps reps r_tr with
     | none=>rw[hl,hr] at bi;cases bi
     | some t2 =>
       rw[hl,hr] at bi;s1[ga,qx] at bi;subst bi;have bk:∀ it ∈ l.toList,(∀ a ∈ it.1,a < 4 ^ n)/\(∀ p ∈ it.2.2.1,∀ a ∈ p.1,a < 4 ^ n) :=
         fun it hit=>ab it (List.mem_append_left _ hit)
       have bs:∀ it ∈ r_tr.toList,(∀ a ∈ it.1,a < 4 ^ n)/\(∀ p ∈ it.2.2.1,∀ a ∈ p.1,a < 4 ^ n) :=
         fun it hit=>ab it (List.mem_append_right _ hit)
       rcases ihl bk hl with ⟨hd1,hs1⟩;rcases ihr bs hr with ⟨hd2,hs2⟩;x1 ⟨IdxTree.zipWith_hasDepth _ hd1 hd2,by rw[cS hd1 hd2,hs1,hs2]⟩
def aJ (nReps:Nat) (o:Option bW) (exp:List bA):Bool :=
 match o with
 | some t=>f7 t exp 0 nReps
 | none=>false
lemma ie {nReps:Nat} {o:Option bW} {exp:List bA}
   (h:aJ nReps o exp=true) :
   ∃ t:bW,o=some t /\
     ∀ k < nReps,an (t.get cN k) =
       match exp[k]? with | some s=>a6 s | none=>0:=by
 cases o with
 | none=>simp[aJ] at h
 | some t =>
   s1[aJ] at h;x1 ⟨t,rfl,fun k hk=>kF h k (qt _) (by o1)⟩
theorem dq {n target_c lcm:Nat} (h1:1 < 4 ^ n) (bi:0 < lcm)
  {F:(Fin (4 ^ n)->ℝ)->ℝ}
  (a2:∀ y,bM n y->0<=F y)
  (bk:∀ y,ac n F y =
   ((target_c*lcm:Nat):ℝ) -
   (((4 ^ n - 1)*lcm:Nat):ℝ)*ac n (fun z=>(z ⟨1,h1⟩) ^ 2) y) :
  ∀ y:Fin (4 ^ n)->ℝ,bM n y->∑ a:Fin (4 ^ n),(y a) ^ 2<=(target_c:ℝ):=by
 intro y hy;have bm:0<=ac n F y:=l6 a2 hy;rw[bk y] at bm;have ak:=kH h1 y;have a0:∑ a:Fin (4 ^ n),(y a) ^ 2 =
   ∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),(y a) ^ 2:=by
  rw[← qs _ _ (qk (⟨0,by p1⟩:Fin (4 ^ n)))];have br:y ⟨0,by p1⟩=0:=hy.1;rw[br];simp
 rw[a0];have ax:((target_c*lcm:Nat):ℝ)=(target_c:ℝ)*(lcm:ℝ):=by push_cast;ring
 have az:(((4 ^ n - 1)*lcm:Nat):ℝ)=((4 ^ n - 1:Nat):ℝ)*(lcm:ℝ):=by push_cast;ring
 rw[ax,az] at bm;have ab:(0:ℝ) < (lcm:ℝ):=Nat.cast_pos.mpr bi;have bc:((4 ^ n - 1:Nat):ℝ)*(lcm:ℝ)*ac n (fun z=>(z ⟨1,h1⟩) ^ 2) y =
   (lcm:ℝ)*∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),(y a) ^ 2:=by
  rw[ak];ring
 rw[bc] at bm;nlinarith
end WitnessStreamCheckers
section TracePolysMatch
def al (ab:List (List Nat × Bool)):List (List Nat × bA) :=
 ab.map fun p=>(p.1,(p.2,1))
lemma ia (n:Nat) (ab:List (List Nat × Bool)) (y:Fin (4 ^ n)->ℝ) :
   ag n (al ab) y=aL n ab y:=by
 induction ab with
 | nil=>rfl
 | cons hd tl ih =>
   rcases hd with ⟨m,neg⟩;change a6 (neg,1)*aa n m y+ag n (al tl) y =
     (if neg then -(1:ℝ) else 1)*aa n m y+aL n tl y
   rw[ih];simp[a6]
lemma i8 (n:Nat) (l1 l2:List (List Nat × Bool)) (y:Fin (4 ^ n)->ℝ) :
   aL n (l1 ++ l2) y=aL n l1 y+aL n l2 y:=by
 induction l1 with
 | nil=>simp[aL]
 | cons hd tl ih =>
   rcases hd with ⟨m,neg⟩;s1[r3,aL,ih];ring
lemma e4 (n:Nat) (l1 l2:List (List Nat × bA)) (y:Fin (4 ^ n)->ℝ) :
   ag n (l1 ++ l2) y=ag n l1 y+ag n l2 y:=by
 induction l1 with
 | nil=>simp[ag]
 | cons hd tl ih =>
   rcases hd with ⟨m,c⟩;s1[r3,ag,ih];ring
lemma b7 (n:Nat) (g:Nat->Option (List Nat × Bool)) (y:Fin (4 ^ n)->ℝ) :
   aL n ((List.range (4 ^ n)).filterMap g) y =
     ∑ a:Fin (4 ^ n),
       match g a.val with
       | some (m,neg)=>(if neg then -(1:ℝ) else 1)*aa n m y
       | none=>0:=by
 have ab:∀ l:List Nat,
     aL n (l.filterMap g) y =
       (l.map fun a=>match g a with
         | some (m,neg)=>(if neg then -(1:ℝ) else 1)*aa n m y
         | none=>0).sum:=by
   intro l;induction l with
   | nil=>rfl
   | cons a tl ih =>
     s1[List.filterMap_cons,qV,rj];cases g a with
     | none=>simp[ih]
     | some p=>rcases p with ⟨m,neg⟩;simp[aL,ih]
 rw[ab];have h1:(List.map (fun a=>match g a with
     | some (m,neg)=>(if neg=true then -(1:ℝ) else 1)*aa n m y
     | none=>0) (List.range (4 ^ n))).sum =
     ∑ a ∈ Finset.range (4 ^ n),match g a with
     | some (m,neg)=>(if neg=true then -(1:ℝ) else 1)*aa n m y
     | none=>0:=by
   rw[← qU _ qX];congr 1;ext x;simp
 rw[h1,← qD]
lemma cY (n:Nat) (g:Nat->Nat->Option (List Nat × Bool)) (y:Fin (4 ^ n)->ℝ) :
   aL n ((List.range (4 ^ n)).flatMap fun a=>(List.range (4 ^ n)).filterMap fun b=>g a b) y =
     ∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),
       match g a.val b.val with
       | some (m,neg)=>(if neg then -(1:ℝ) else 1)*aa n m y
       | none=>0:=by
 have ak:∀ (l:List Nat),
     aL n (l.flatMap fun a=>(List.range (4 ^ n)).filterMap fun b=>g a b) y =
       (l.map fun a=>aL n ((List.range (4 ^ n)).filterMap fun b=>g a b) y).sum:=by
   intro l;induction l with
   | nil=>rfl
   | cons a tl ih =>
     s1[List.flatMap_cons,i8,qV,rj,ih]
 rw[ak];have ab:∀ a:Nat,
     aL n ((List.range (4 ^ n)).filterMap fun b=>g a b) y =
       ∑ b:Fin (4 ^ n),
         match g a b.val with
         | some (m,neg)=>(if neg then -(1:ℝ) else 1)*aa n m y
         | none=>0:=fun a=>b7 n (g a) y
 simp_rw [ab];have h1:(List.map (fun a=>∑ b:Fin (4 ^ n),match g a b.val with
     | some (m,neg)=>(if neg=true then -(1:ℝ) else 1)*aa n m y
     | none=>0) (List.range (4 ^ n))).sum =
     ∑ a ∈ Finset.range (4 ^ n),∑ b:Fin (4 ^ n),match g a b.val with
     | some (m,neg)=>(if neg=true then -(1:ℝ) else 1)*aa n m y
     | none=>0:=by
   rw[← qU _ qX];congr 1;ext x;simp
 rw[h1,← qD]
lemma ib (n:Nat) (g:Nat->List (List Nat × bA)) (y:Fin (4 ^ n)->ℝ) :
   ag n ((List.range (4 ^ n)).flatMap g) y =
     ∑ a:Fin (4 ^ n),ag n (g a.val) y:=by
 have ab:∀ l:List Nat,
     ag n (l.flatMap g) y=(l.map fun a=>ag n (g a) y).sum:=by
   intro l;induction l with
   | nil=>rfl
   | cons a tl ih=>s1[List.flatMap_cons,e4,qV,rj,ih]
 rw[ab,qD (fun a=>ag n (g a) y) (4 ^ n),
     ← qU _ (qX)]
 congr 1;ext x;simp
def ao:List (List Nat × bA) :=
 [([],(false,1)),([1,1],(true,1))]
lemma eY {n:Nat} (h1:1 < 4 ^ n) (y:Fin (4 ^ n)->ℝ) :
  ag n ao y=1 - (y ⟨1,h1⟩) ^ 2:=by
 s1[ao,ag,aa,a6,h1,↓reduceDIte,qm,
  ↓reduceIte,Nat.cast_one,su,sr]
 ring
def gB (m c_sub:Nat):List (List Nat × bA) :=
 [([],(false,c_sub)),([1],(true,2*c_sub)),([1,1],(false,c_sub))] ++
 ((List.range (4 ^ (m+1))).flatMap fun a =>
  if 2<=a/\a < (a ^^^ 1)/\ad (m+1) 1 a=false then
   [([a,a],(true,1)),([a ^^^ 1,a ^^^ 1],(true,1)),
    ([a,a ^^^ 1],(if ah (m+1) a (a ^^^ 1) % 4 == 0 then true else false,2))]
  else [])
lemma eZ (m c_sub:Nat) (y:Fin (4 ^ (m+1))->ℝ) :
   ag (m+1) (gB m c_sub) y=bK m (c_sub:ℝ) y:=by
 have br:1 < 4 ^ (m+1):=by
   have:1<=4 ^ m:=qY _ _ (by d1)
   have:4 ^ (m+1)=4*4 ^ m:=by ring
   omega
 rw[gi,jf];unfold gB dP;rw[e4,ib];have bi:ag (m+1) [([],(false,c_sub)),([1],(true,2*c_sub)),([1,1],(false,c_sub))] y =
     (c_sub:ℝ)*(1 - y ⟨1,br⟩) ^ 2:=by
   s1[ag,aa,a6,br,↓reduceDIte,qm,↓reduceIte,
     Nat.cast_mul,qS,su,sr]
   ring
 rw[bi];have bk:(∑ a:Fin (4 ^ (m+1)),
     ag (m+1)
       (if 2<=a.val/\a.val < (a.val ^^^ 1)/\ad (m+1) 1 a.val=false then
         [([a.val,a.val],(true,1)),([a.val ^^^ 1,a.val ^^^ 1],(true,1)),
          ([a.val,a.val ^^^ 1],(if ah (m+1) a.val (a.val ^^^ 1) % 4 == 0 then true else false,2))]
       else []) y) =
     -(∑ a:Fin (4 ^ (m+1)),if a.val ≠ 0/\a.val ≠ 1/\ad (m+1) 1 a.val=false then (y a) ^ 2 else 0) -
     2*∑ a:Fin (4 ^ (m+1)),
       if 2<=a.val/\a.val < (a.val ^^^ 1)/\ad (m+1) 1 a.val=false then
         (if ah (m+1) a.val (a.val ^^^ 1) % 4=0 then (1:ℝ) else -1) *
           y a*y ⟨a.val ^^^ 1,ay a.isLt br⟩
       else 0:=by
   have ab:∑ a:Fin (4 ^ (m+1)),
       (if a.val ≠ 0/\a.val ≠ 1/\ad (m+1) 1 a.val=false then (y a) ^ 2 else 0) =
       ∑ a:Fin (4 ^ (m+1)),
         if 2<=a.val/\a.val < (a.val ^^^ 1)/\ad (m+1) 1 a.val=false then
           (y a) ^ 2+(y ⟨a.val ^^^ 1,ay a.isLt br⟩) ^ 2
         else 0:=by
     let bs:Fin (4 ^ (m+1)) ≃ Fin (4 ^ (m+1)) :=
       { toFun:=fun a=>⟨a.val ^^^ 1,ay a.isLt br⟩
         invFun:=fun a=>⟨a.val ^^^ 1,ay a.isLt br⟩
         left_inv:=fun a=>Fin.ext (by simp)
         right_inv:=fun a=>Fin.ext (by simp) }
     have bz:(∑ a:Fin (4 ^ (m+1)),
         if a.val ≠ 0/\a.val ≠ 1/\(a.val ^^^ 1) < a.val/\ad (m+1) 1 a.val=false then (y a) ^ 2 else 0) =
         ∑ a:Fin (4 ^ (m+1)),
           if 2<=a.val/\a.val < (a.val ^^^ 1)/\ad (m+1) 1 a.val=false then
             (y ⟨a.val ^^^ 1,ay a.isLt br⟩) ^ 2
           else 0:=by
       e1 Fintype.sum_equiv bs _ _ fun a=>?_
       have b0:ad (m+1) 1 (a.val ^^^ 1)=ad (m+1) 1 a.val:=bX _ 1 a.val;have b1:(a.val ^^^ 1) ^^^ 1=a.val:=by simp
       have bm:(a.val ≠ 0/\a.val ≠ 1/\(a.val ^^^ 1) < a.val/\ad (m+1) 1 a.val=false) ↔
           (2<=(a.val ^^^ 1)/\(a.val ^^^ 1) < ((a.val ^^^ 1) ^^^ 1)/\ad (m+1) 1 (a.val ^^^ 1)=false):=by
         rw[b0,b1];constructor
         . rintro ⟨h0,h1',hlt,hs⟩
           e1 ⟨?_,hlt,hs⟩
           by_contra h2
           have b2:a.val ^^^ 1=0 ∨ a.val ^^^ 1=1:=by o1
           rcases b2 with b2 | b2
           . a1 h1';have:=sm (· ^^^ 1) b2;simp at this;x1 this
           . a1 h0;have:=sm (· ^^^ 1) b2;simp at this;x1 sm Fin.val this
         . rintro ⟨h2,hlt,hs⟩;x1 ⟨by o1,by o1,hlt,hs⟩
       by_cases hc:a.val ≠ 0/\a.val ≠ 1/\(a.val ^^^ 1) < a.val/\ad (m+1) 1 a.val=false
       . have hc':=bm.mp hc
         rw[sk hc];change _ = if 2<=(a.val ^^^ 1)/\(a.val ^^^ 1) < ((a.val ^^^ 1) ^^^ 1)/\ad (m+1) 1 (a.val ^^^ 1)=false then _ else 0
         rw[sk hc'];have bx:(⟨(bs a).val ^^^ 1,ay (bs a).isLt br⟩:Fin (4 ^ (m+1)))=a:=Fin.ext b1;rw[bx]
       . have hc':¬(2<=(a.val ^^^ 1)/\(a.val ^^^ 1) < ((a.val ^^^ 1) ^^^ 1)/\ad (m+1) 1 (a.val ^^^ 1)=false) :=
           fun h=>hc (bm.mpr h)
         rw[sl hc];change 0=if 2<=(a.val ^^^ 1)/\(a.val ^^^ 1) < ((a.val ^^^ 1) ^^^ 1)/\ad (m+1) 1 (a.val ^^^ 1)=false then _ else 0
         rw[sl hc']
     have a0:∑ a:Fin (4 ^ (m+1)),
         (if a.val ≠ 0/\a.val ≠ 1/\ad (m+1) 1 a.val=false then (y a) ^ 2 else 0) =
         (∑ a:Fin (4 ^ (m+1)),if 2<=a.val/\a.val < (a.val ^^^ 1)/\ad (m+1) 1 a.val=false then (y a) ^ 2 else 0) +
         (∑ a:Fin (4 ^ (m+1)),if a.val ≠ 0/\a.val ≠ 1/\(a.val ^^^ 1) < a.val/\ad (m+1) 1 a.val=false then (y a) ^ 2 else 0):=by
       rw[← qn];a1 qj rfl;intro a _;have a2:a.val ≠ a.val ^^^ 1:=by
         intro h;have:=sm (a.val ^^^ ·) h;simp at this
       by_cases hbase:a.val ≠ 0/\a.val ≠ 1/\ad (m+1) 1 a.val=false
       . by_cases hlt:a.val < a.val ^^^ 1
         . have ak:2<=a.val/\a.val < a.val ^^^ 1/\ad (m+1) 1 a.val=false:=⟨by o1,hlt,hbase.2.2⟩
           have ax:¬(a.val ≠ 0/\a.val ≠ 1/\a.val ^^^ 1 < a.val/\ad (m+1) 1 a.val=false):=fun hh=>by o1
           rw[sk hbase,sk ak,sl ax,sr]
         . have ak:¬(2<=a.val/\a.val < a.val ^^^ 1/\ad (m+1) 1 a.val=false):=fun hh=>hlt hh.2.1
           have ax:a.val ≠ 0/\a.val ≠ 1/\a.val ^^^ 1 < a.val/\ad (m+1) 1 a.val=false:=⟨hbase.1,hbase.2.1,by o1,hbase.2.2⟩;rw[sk hbase,sl ak,sk ax,st]
       . have ak:¬(2<=a.val/\a.val < a.val ^^^ 1/\ad (m+1) 1 a.val=false):=fun hh=>hbase ⟨by o1,by o1,hh.2.2⟩
         have ax:¬(a.val ≠ 0/\a.val ≠ 1/\a.val ^^^ 1 < a.val/\ad (m+1) 1 a.val=false):=fun hh=>hbase ⟨hh.1,hh.2.1,hh.2.2.2⟩;rw[sl hbase,sl ak,sl ax,sr]
     rw[a0,bz,← qn];a1 qj rfl;intro a _;split_ifs <;> ring
   rw[ab,qu,← rE,← rD];a1 qj rfl;intro a _;by_cases hc:2<=a.val/\a.val < (a.val ^^^ 1)/\ad (m+1) 1 a.val=false
   . rw[sk hc,sk hc,sk hc]
     have bc:a.val ^^^ 1 < 4 ^ (m+1):=ay a.isLt br;s1[ag,aa,a.isLt,bc,↓reduceDIte,a6,Nat.cast_one,qS,su,sr];by_cases hp:ah (m+1) a.val (a.val ^^^ 1) % 4=0
     . s1[hp,beq_self_eq_true,↓reduceIte];ring
     . have ca:(ah (m+1) a.val (a.val ^^^ 1) % 4 == 0)=false:=beq_false_of_ne hp
       s1[hp,ca,qm,↓reduceIte];ring
   . rw[sl hc,sl hc,sl hc];simp[ag]
 rw[bk];ring
def my:List (List Nat × Bool):=[([],false)]
def mx (n:Nat):List (List Nat × Bool) :=
 (List.range (4 ^ n)).filterMap fun a =>
  if a ≠ 0 then some ([a,a],false) else none
def e6 (n:Nat):List (List Nat × Bool) :=
 (List.range (4 ^ n)).flatMap fun a =>
  (List.range (4 ^ n)).filterMap fun b =>
   let c:=a ^^^ b;if 1<=a/\a < b/\b < c/\ad n a b=false then
    some ([a,b,c],!(ah n a b % 4 == 0))
   else none
lemma iD (n:Nat) (y:Fin (4 ^ n)->ℝ) :
  aL n my y=1:=by
 simp[my,aL,aa]
lemma iC (n:Nat) (y:Fin (4 ^ n)->ℝ) :
  aL n (mx n) y =
   ∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),(y a) ^ 2:=by
 unfold mx;rw[b7];rw[← qs _ _ (qk (⟨0,by p1⟩:Fin (4 ^ n)))];s1[ne_eq,not_true_eq_false,↓reduceIte,st];a1 qj rfl;intro a ha;have ab:a.val ≠ 0:=fun h=>(Finset.mem_erase.mp ha).1 (Fin.ext h);s1[ab,sn,↓reduceIte,qm,sv,aa,a.isLt,↓reduceDIte,su,sq]
lemma gp (a b c:Nat) (x:ℝ) (h1:a ≠ b) (h2:a ≠ c) (h3:b ≠ c) :
   x=(if a < b/\b < c then x else 0)+(if a < c/\c < b then x else 0) +
       (if b < a/\a < c then x else 0)+(if b < c/\c < a then x else 0) +
       (if c < a/\a < b then x else 0)+(if c < b/\b < a then x else 0):=by
 by_cases hab:a < b
 . by_cases a0:b < c
   . have ax:a < c:=lt_trans hab a0
     s1[hab,a0,ax,and_self,show ¬(c < b) by o1,show ¬(b < a) by o1,
       show ¬(c < a) by o1,sA,sB,↓reduceIte];ring
   . by_cases ax:a < c
     . have ab:c < b:=by o1
       s1[hab,a0,ax,ab,and_self,show ¬(b < a) by o1,show ¬(c < a) by o1,
         sA,sB,↓reduceIte];ring
     . have ak:c < a:=by o1
       s1[hab,a0,ax,ak,and_self,show ¬(b < a) by o1,
         sA,sB,↓reduceIte];ring
 . have az:b < a:=by o1
   by_cases ax:a < c
   . have a0:b < c:=lt_trans az ax
     s1[hab,az,ax,a0,and_self,show ¬(c < a) by o1,show ¬(c < b) by o1,
       sA,sB,↓reduceIte];ring
   . by_cases a0:b < c
     . have ak:c < a:=by o1
       s1[hab,az,a0,ax,ak,and_self,show ¬(c < b) by o1,
         sA,sB,↓reduceIte];ring
     . have ab:c < b:=by o1
       s1[hab,az,a0,ax,ab,and_self,
         sA,sB,↓reduceIte];ring
lemma ic (x y:Nat) (h:x ^^^ y ^^^ 1=1):x=y:=by
 a1 qA;intro i
 have hi:=sm (fun z=>z.testBit i) h;s1[qQ] at hi;cases hx:x.testBit i <;> cases hy:y.testBit i <;> cases h1:(1:Nat).testBit i <;>
  s1[hx,hy,h1] at hi ⊢ <;> cases hi
lemma iw (x y:Nat) (h:y=x ^^^ y ^^^ 1):x=1:=by
 a1 qA;intro i
 have hi:=sm (fun z=>z.testBit i) h;s1[qQ] at hi;cases hx:x.testBit i <;> cases hy:y.testBit i <;> cases h1:(1:Nat).testBit i <;>
  s1[hx,hy,h1] at hi ⊢ <;> cases hi
lemma iB (n:Nat) (y:Fin (4 ^ n)->ℝ) :
   aL n (e6 n) y=lK n y:=by
 let fI3 (a b:Fin (4 ^ n)):ℝ :=
   if a.val ≠ 0/\b.val ≠ 0/\b.val ≠ a.val/\ad n a.val b.val=false then
     (if ah n a.val b.val % 4=0 then (1:ℝ) else -1) *
       y a*y b*y ⟨a.val ^^^ b.val,ay a.isLt b.isLt⟩
   else 0
 have ds:((cB n y*cB n y*cB n y).trace).re / (2 ^ n:ℝ) =
     ∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),fI3 a b:=by
   have cp:(cB n y*cB n y*cB n y).trace =
       ∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),
       ∑ b ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),
       ∑ c ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),
         (y a:ℂ)*(y b:ℂ)*(y c:ℂ)*(ae n a.val*ae n b.val*ae n c.val).trace:=by
     unfold cB;have h1:(∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),(y a:ℂ) • ae n a.val) *
         (∑ b ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),(y b:ℂ) • ae n b.val) =
         ∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),
         ∑ b ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),
           ((y a:ℂ)*(y b:ℂ)) • (ae n a.val*ae n b.val):=by
       rw[qN];a1 qj rfl;intro a _;rw[qO];a1 qj rfl;intro b _;rw[ql,qo,smul_smul]
     rw[h1,qN,qB];a1 qj rfl;intro a _;rw[qN,qB];a1 qj rfl;intro b _;rw[qO,qB];a1 qj rfl;intro c _;rw[ql,qo,Matrix.trace_smul,Matrix.trace_smul];s1[smul_eq_mul];ring
   rw[cp,rn];have bm:∀ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),
       (∑ b ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),
        ∑ c ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),
          (y a:ℂ)*(y b:ℂ)*(y c:ℂ)*(ae n a.val*ae n b.val*ae n c.val).trace).re =
       ∑ b:Fin (4 ^ n),fI3 a b*(2 ^ n:ℝ):=by
     intro a ha;have br:a.val ≠ 0:=fun h=>(Finset.mem_erase.mp ha).1 (Fin.ext h);rw[rn];rw[← qs _ _ (qk (⟨0,by p1⟩:Fin (4 ^ n)))];have du:fI3 a ⟨0,by p1⟩=0:=by simp[fI3]
     rw[du,sp,st];a1 qj rfl;intro b hb;have dv:b.val ≠ 0:=fun h=>(Finset.mem_erase.mp hb).1 (Fin.ext h);let c0:Fin (4 ^ n):=⟨a.val ^^^ b.val,ay a.isLt b.isLt⟩;have bs:∑ c ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),
         (y a:ℂ)*(y b:ℂ)*(y c:ℂ)*(ae n a.val*ae n b.val*ae n c.val).trace =
         if b.val ≠ a.val then
           (y a:ℂ)*(y b:ℂ)*(y c0:ℂ)*(b6 (ah n a.val b.val)*(2 ^ n:ℂ))
         else 0:=by
       have cs:∀ c:Fin (4 ^ n),
           (y a:ℂ)*(y b:ℂ)*(y c:ℂ)*(ae n a.val*ae n b.val*ae n c.val).trace =
           if c=c0 then (y a:ℂ)*(y b:ℂ)*(y c0:ℂ)*(b6 (ah n a.val b.val)*(2 ^ n:ℂ)) else 0:=by
         intro c;rw[fK];by_cases hcc:c=c0
         . subst hcc;simp[c0]
         . have eq:c.val ≠ a.val ^^^ b.val:=fun h=>hcc (Fin.ext h)
           simp[hcc,eq]
       simp_rw [cs];rw[qL];have a2:c0 ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)) ↔ b.val ≠ a.val:=by
         rw[Finset.mem_erase];s1[qk,and_true,ne_eq];constructor
         . intro hc0 hba;a1 hc0;a1 Fin.ext;simp[c0,hba]
         . intro hba hc0;a1 hba
           have h0:a.val ^^^ b.val=0:=sm Fin.val hc0;have:=sm (a.val ^^^ ·) h0;simp at this;x1 this
       by_cases hba:b.val ≠ a.val
       . rw[sk (a2.mpr hba),sk hba]
       . rw[sl (fun h=>hba (a2.mp h)),sl hba]
     rw[bs];by_cases hba:b.val ≠ a.val
     . rw[sk hba]
       have bc:((y a:ℂ)*(y b:ℂ)*(y c0:ℂ)*(b6 (ah n a.val b.val)*(2 ^ n:ℂ))).re =
           (b6 (ah n a.val b.val)).re*(y a*y b*y c0*(2 ^ n:ℝ)):=by
         have hr:(y a:ℂ)*(y b:ℂ)*(y c0:ℂ)*(b6 (ah n a.val b.val)*(2 ^ n:ℂ)) =
             (((y a*y b*y c0*(2 ^ n:ℝ):ℝ):ℂ))*b6 (ah n a.val b.val):=by
           push_cast;ring
         rw[hr,sc];ring
       rw[bc,oe];cases hs:ad n a.val b.val
       . have ab:a.val ≠ 0/\b.val ≠ 0/\b.val ≠ a.val/\ad n a.val b.val=false:=⟨br,dv,hba,hs⟩
         dsimp only [fI3];rw[sk ab];dsimp only [c0];rcases bE n a.val b.val hs with h0 | h2
         . simp[h0]
         . simp[h2]
       . have ab:¬(a.val ≠ 0/\b.val ≠ 0/\b.val ≠ a.val/\ad n a.val b.val=false):=by simp[hs]
         s1[fI3,ab,↓reduceIte,sp];rcases cP n a.val b.val hs with h1 | h3
         . simp[h1]
         . simp[h3]
     . rw[sl hba,rq]
       simp[fI3,hba]
   rw[qj rfl bm];have fl:∑ b:Fin (4 ^ n),fI3 ⟨0,by p1⟩ b*(2 ^ n:ℝ)=0:=by
     a1 qE;intro b _;simp[fI3]
   have b0:∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ n)),∑ b:Fin (4 ^ n),fI3 a b*(2 ^ n:ℝ) =
       ∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),fI3 a b*(2 ^ n:ℝ):=by
     rw[← qs _ _ (qk (⟨0,by p1⟩:Fin (4 ^ n))),fl,st]
   rw[b0];have c1:∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),fI3 a b*(2 ^ n:ℝ) =
       (∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),fI3 a b)*(2 ^ n:ℝ):=by
     rw[qz];a1 qj rfl;intro a _;rw[qz]
   rw[c1,mul_div_cancel_right₀ _ (by p1)]
 have b1:aL n (e6 n) y =
     ∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),
       if a.val < b.val/\b.val < (a.val ^^^ b.val) then fI3 a b else 0:=by
   unfold e6;rw[cY];a1 qj rfl;intro a _;a1 qj rfl;intro b _;by_cases hord:a.val < b.val/\b.val < (a.val ^^^ b.val)
   . rw[sk hord]
     by_cases ha1:1<=a.val
     . by_cases hs:ad n a.val b.val=false
       . have ak:1<=a.val/\a.val < b.val/\b.val < (a.val ^^^ b.val)/\ad n a.val b.val=false :=
           ⟨ha1,hord.1,hord.2,hs⟩
         have bx:a.val ≠ 0/\b.val ≠ 0/\b.val ≠ a.val/\ad n a.val b.val=false :=
           ⟨by o1,by o1,by o1,hs⟩
         dsimp only;rw[sk ak];dsimp only [fI3];rw[sk bx];s1[aa,a.isLt,b.isLt,ay a.isLt b.isLt,↓reduceDIte,su];by_cases hp:ah n a.val b.val % 4=0
         . simp[hp];ring
         . have go:(ah n a.val b.val % 4 == 0)=false:=beq_false_of_ne hp
           simp[hp,go];ring
       . have ak:¬(1<=a.val/\a.val < b.val/\b.val < (a.val ^^^ b.val)/\ad n a.val b.val=false):=fun h=>hs h.2.2.2
         have bx:¬(a.val ≠ 0/\b.val ≠ 0/\b.val ≠ a.val/\ad n a.val b.val=false):=fun h=>hs h.2.2.2;dsimp only [fI3];rw[sl ak,sl bx]
     . have br:a.val=0:=by o1
       have:a.val ^^^ b.val=b.val:=by simp[br]
       omega
   . rw[sl hord]
     have ak:¬(1<=a.val/\a.val < b.val/\b.val < (a.val ^^^ b.val)/\ad n a.val b.val=false) :=
       fun h=>hord ⟨h.2.1,h.2.2.1⟩
     dsimp only;rw[sl ak]
 have bi:∀ a b:Fin (4 ^ n),fI3 b a=fI3 a b:=by
   intro a b;unfold fI3;have az:(b.val ≠ 0/\a.val ≠ 0/\a.val ≠ b.val/\ad n b.val a.val=false) ↔
       (a.val ≠ 0/\b.val ≠ 0/\b.val ≠ a.val/\ad n a.val b.val=false):=by
     rw[bG];constructor <;> rintro ⟨h1,h2,h3,h4⟩ <;> x1 ⟨h2,h1,Ne.symm h3,h4⟩
   by_cases h:a.val ≠ 0/\b.val ≠ 0/\b.val ≠ a.val/\ad n a.val b.val=false
   . rw[sk (az.mpr h),sk h,cI n b.val a.val (by rw[bG];x1 h.2.2.2)]
     have a0:(⟨b.val ^^^ a.val,ay b.isLt a.isLt⟩:Fin (4 ^ n))=⟨a.val ^^^ b.val,ay a.isLt b.isLt⟩ :=
       Fin.ext (qI b.val a.val)
     rw[a0];ring
   . rw[sl (fun hh=>h (az.mp hh)),sl h]
 have bz:∀ a b:Fin (4 ^ n),fI3 a ⟨a.val ^^^ b.val,ay a.isLt b.isLt⟩=fI3 a b:=by
   intro a b;unfold fI3;have ax:a.val ^^^ (a.val ^^^ b.val)=b.val:=by rw[← qK,qM,rc]
   have hc:ad n a.val (a.val ^^^ b.val)=ad n a.val b.val:=by
     rw[qI a.val b.val,bX]
   have az:(a.val ≠ 0/\(a.val ^^^ b.val) ≠ 0/\(a.val ^^^ b.val) ≠ a.val/\ad n a.val (a.val ^^^ b.val)=false) ↔
       (a.val ≠ 0/\b.val ≠ 0/\b.val ≠ a.val/\ad n a.val b.val=false):=by
     rw[hc];constructor
     . rintro ⟨br,hc0,hca,hs⟩
       e1 ⟨br,?_,?_,hs⟩
       . intro dv;a1 hca;simp[dv]
       . intro hba;a1 hc0;simp[hba]
     . rintro ⟨br,dv,hba,hs⟩
       e1 ⟨br,?_,?_,hs⟩
       . intro hc0;a1 hba;have:=sm (a.val ^^^ ·) hc0;simp at this;x1 this
       . intro hca;a1 dv;have:=sm (a.val ^^^ ·) hca;simp at this;x1 sm Fin.val this
   by_cases h:a.val ≠ 0/\b.val ≠ 0/\b.val ≠ a.val/\ad n a.val b.val=false
   . rw[sk (az.mpr h),sk h,fB n a.val b.val h.2.2.2]
     have a0:(⟨a.val ^^^ (a.val ^^^ b.val),ay a.isLt (ay a.isLt b.isLt)⟩:Fin (4 ^ n))=b :=
       Fin.ext ax
     rw[a0];ring
   . rw[sl (fun hh=>h (az.mp hh)),sl h]
 let S:ℝ:=∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),if a.val < b.val/\b.val < (a.val ^^^ b.val) then fI3 a b else 0
 let b2:Fin (4 ^ n) × Fin (4 ^ n) ≃ Fin (4 ^ n) × Fin (4 ^ n) :=
   { toFun:=fun p=>(p.2,p.1),invFun:=fun p=>(p.2,p.1),left_inv:=fun _=>rfl,right_inv:=fun _=>rfl }
 let c2:Fin (4 ^ n) × Fin (4 ^ n) ≃ Fin (4 ^ n) × Fin (4 ^ n) :=
   { toFun:=fun p=>(p.1,⟨p.1.val ^^^ p.2.val,ay p.1.isLt p.2.isLt⟩)
     invFun:=fun p=>(p.1,⟨p.1.val ^^^ p.2.val,ay p.1.isLt p.2.isLt⟩)
     left_inv:=fun p=>Prod.ext rfl (Fin.ext (by simp))
     right_inv:=fun p=>Prod.ext rfl (Fin.ext (by simp)) }
 have bk:S=∑ p:Fin (4 ^ n) × Fin (4 ^ n),if p.1.val < p.2.val/\p.2.val < (p.1.val ^^^ p.2.val) then fI3 p.1 p.2 else 0 :=
   (Fintype.sum_prod_type (fun p:Fin (4 ^ n) × Fin (4 ^ n) =>
     if p.1.val < p.2.val/\p.2.val < (p.1.val ^^^ p.2.val) then fI3 p.1 p.2 else 0)).symm
 have hd:(∑ p:Fin (4 ^ n) × Fin (4 ^ n),if p.1.val < (p.1.val ^^^ p.2.val)/\(p.1.val ^^^ p.2.val) < p.2.val then fI3 p.1 p.2 else 0)=S:=by
   rw[bk];e1 Fintype.sum_equiv c2 _ _ fun p=>?_;s1[c2,Equiv.coe_fn_mk,bz];have ax:p.1.val ^^^ (p.1.val ^^^ p.2.val)=p.2.val:=by simp
   rw[ax]
 have hf:(∑ p:Fin (4 ^ n) × Fin (4 ^ n),if p.2.val < p.1.val/\p.1.val < (p.1.val ^^^ p.2.val) then fI3 p.1 p.2 else 0)=S:=by
   rw[bk];e1 Fintype.sum_equiv b2 _ _ fun p=>?_;s1[b2,Equiv.coe_fn_mk,bi,qI p.2.val p.1.val]
 have hg:(∑ p:Fin (4 ^ n) × Fin (4 ^ n),if p.2.val < (p.1.val ^^^ p.2.val)/\(p.1.val ^^^ p.2.val) < p.1.val then fI3 p.1 p.2 else 0)=S:=by
   rw[← hd];e1 Fintype.sum_equiv b2 _ _ fun p=>?_;s1[b2,Equiv.coe_fn_mk,bi,qI p.2.val p.1.val]
 have hi:(∑ p:Fin (4 ^ n) × Fin (4 ^ n),if (p.1.val ^^^ p.2.val) < p.1.val/\p.1.val < p.2.val then fI3 p.1 p.2 else 0)=S:=by
   rw[← hf];e1 Fintype.sum_equiv c2 _ _ fun p=>?_;s1[c2,Equiv.coe_fn_mk,bz];have ax:p.1.val ^^^ (p.1.val ^^^ p.2.val)=p.2.val:=by simp
   rw[ax]
 have hj:(∑ p:Fin (4 ^ n) × Fin (4 ^ n),if (p.1.val ^^^ p.2.val) < p.2.val/\p.2.val < p.1.val then fI3 p.1 p.2 else 0)=S:=by
   rw[← hi];e1 Fintype.sum_equiv b2 _ _ fun p=>?_;s1[b2,Equiv.coe_fn_mk,bi,qI p.2.val p.1.val]
 have hk:∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),fI3 a b=6*S:=by
   rw[show (∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),fI3 a b) =
       ∑ p:Fin (4 ^ n) × Fin (4 ^ n),fI3 p.1 p.2 from
     (Fintype.sum_prod_type (fun p:Fin (4 ^ n) × Fin (4 ^ n)=>fI3 p.1 p.2)).symm]
   have ca:∀ p:Fin (4 ^ n) × Fin (4 ^ n),fI3 p.1 p.2 =
       (if p.1.val < p.2.val/\p.2.val < (p.1.val ^^^ p.2.val) then fI3 p.1 p.2 else 0) +
       (if p.1.val < (p.1.val ^^^ p.2.val)/\(p.1.val ^^^ p.2.val) < p.2.val then fI3 p.1 p.2 else 0) +
       (if p.2.val < p.1.val/\p.1.val < (p.1.val ^^^ p.2.val) then fI3 p.1 p.2 else 0) +
       (if p.2.val < (p.1.val ^^^ p.2.val)/\(p.1.val ^^^ p.2.val) < p.1.val then fI3 p.1 p.2 else 0) +
       (if (p.1.val ^^^ p.2.val) < p.1.val/\p.1.val < p.2.val then fI3 p.1 p.2 else 0) +
       (if (p.1.val ^^^ p.2.val) < p.2.val/\p.2.val < p.1.val then fI3 p.1 p.2 else 0):=by
     intro p;by_cases hbase:p.1.val ≠ 0/\p.2.val ≠ 0/\p.2.val ≠ p.1.val/\ad n p.1.val p.2.val=false
     . have da:p.1.val ≠ p.2.val:=Ne.symm hbase.2.2.1
       have db:p.1.val ≠ p.1.val ^^^ p.2.val:=fun h=>hbase.2.1 (by have:=sm (p.1.val ^^^ ·) h;simp at this;x1 this.symm);have dp:p.2.val ≠ p.1.val ^^^ p.2.val:=fun h=>hbase.1 (by have:=sm (· ^^^ p.2.val) h;simp at this;x1 this.symm);x1 gp p.1.val p.2.val (p.1.val ^^^ p.2.val) (fI3 p.1 p.2) da db dp
     . have hz:fI3 p.1 p.2=0:=by dsimp only [fI3];rw[sl hbase]
       simp[hz]
   rw[qj rfl (fun p _=>ca p)];s1[qn];rw[← bk,hd,hf,hg,hi,hj];ring
 rw[b1];unfold lK;rw[show ((cB n y*cB n y*cB n y).trace).re / (6*(2 ^ n:ℝ)) =
       (((cB n y*cB n y*cB n y).trace).re / (2 ^ n:ℝ)) / 6 by ring,
     ds,hk]
 ring
def iV:List (List Nat × Bool):=[([1],false)]
def iU:List (List Nat × Bool):=[([1,1,1],false)]
def jK (n:Nat):List (List Nat × Bool) :=
 (List.range (4 ^ n)).filterMap fun a =>
  if 2<=a/\a < (a ^^^ 1)/\ad n 1 a=false then
   some ([a,a ^^^ 1],!(ah n a (a ^^^ 1) % 4 == 0))
  else none
def gz (n:Nat):List (List Nat × Bool) :=
 (List.range (4 ^ n)).filterMap fun a =>
  if 2<=a/\ad n 1 a=false then some ([1,a,a],false) else none
def gA (n:Nat):List (List Nat × Bool) :=
 (List.range (4 ^ n)).filterMap fun a =>
  if 2<=a/\ad n 1 a=true then some ([1,a,a],false) else none
def id (n:Nat):List (List Nat × Bool) :=
 (List.range (4 ^ n)).flatMap fun a =>
  (List.range (4 ^ n)).filterMap fun b =>
   let c:=a ^^^ b ^^^ 1;if 2<=a/\a < b/\b < c/\ad n 1 a=false/\ad n 1 b=false/\ad n a b=false then
    some ([a,b,c],!((ah n a b+ah n (a ^^^ b) c) % 4 == 0))
   else none
def cQ (n:Nat):List (List Nat × Bool) :=
 (List.range (4 ^ n)).flatMap fun b =>
  (List.range (4 ^ n)).filterMap fun c =>
   let a:=b ^^^ c ^^^ 1;if b < c/\ad n 1 b=true/\ad n 1 c=true/\ad n b c=false then
    some (cw [a,b,c],!((ah n a (b ^^^ c)+ah n b c) % 4 == 0))
   else none
lemma eX {n:Nat} (h1:1 < 4 ^ n) (y:Fin (4 ^ n)->ℝ) :
  aL n iV y=y ⟨1,h1⟩:=by
 simp[iV,aL,aa,h1]
lemma eW {n:Nat} (h1:1 < 4 ^ n) (y:Fin (4 ^ n)->ℝ) :
  aL n iU y=(y ⟨1,h1⟩) ^ 3:=by
 simp[iU,aL,aa,h1];ring
lemma e8 {n:Nat} (h1:1 < 4 ^ n) (y:Fin (4 ^ n)->ℝ) :
   aL n (jK n) y=dP n h1 y:=by
 unfold jK dP;rw[b7];a1 qj rfl;intro a _;by_cases hc:2<=a.val/\a.val < (a.val ^^^ 1)/\ad n 1 a.val=false
 . rw[sk hc,sk hc]
   dsimp only;s1[aa,a.isLt,ay a.isLt h1,↓reduceDIte,su];by_cases hp:ah n a.val (a.val ^^^ 1) % 4=0
   . simp[hp]
   . have ab:(ah n a.val (a.val ^^^ 1) % 4 == 0)=false:=beq_false_of_ne hp
     simp[hp,ab]
 . rw[sl hc,sl hc]
lemma eF {n:Nat} (h1:1 < 4 ^ n) (y:Fin (4 ^ n)->ℝ) :
   aL n (gz n) y =
     y ⟨1,h1⟩*(((aG n y*aG n y).trace).re / (2 ^ n:ℝ)):=by
 rw[jf,qu];unfold gz;rw[b7];a1 qj rfl;intro a _;have ab:(2<=a.val/\ad n 1 a.val=false) ↔ (a.val ≠ 0/\a.val ≠ 1/\ad n 1 a.val=false):=by
   constructor
   . intro h;x1 ⟨by o1,by o1,h.2⟩
   . intro h;x1 ⟨by o1,h.2.2⟩
 by_cases hc:2<=a.val/\ad n 1 a.val=false
 . rw[sk hc,sk (ab.mp hc)]
   s1[qm,↓reduceIte,sv,aa,h1,a.isLt,↓reduceDIte,su];ring
 . rw[sl hc,sl (fun h=>hc (ab.mpr h)),so]
lemma eG {n:Nat} (h1:1 < 4 ^ n) (y:Fin (4 ^ n)->ℝ) :
   aL n (gA n) y =
     y ⟨1,h1⟩*(((bo n y*bo n y).trace).re / (2 ^ n:ℝ)):=by
 rw[o6,qu];unfold gA;rw[b7];a1 qj rfl;intro a _;have ab:(2<=a.val/\ad n 1 a.val=true) ↔ ad n 1 a.val=true:=by
   constructor
   . x1 fun h=>h.2
   . intro hs
     e1 ⟨?_,hs⟩
     by_contra h2
     have:a.val=0 ∨ a.val=1:=by o1
     rcases this with h0 | h1'
     . rw[h0,dM] at hs;cases hs
     . rw[h1',df] at hs;cases hs
 by_cases hc:2<=a.val/\ad n 1 a.val=true
 . rw[sk hc,sk (ab.mp hc)]
   s1[qm,↓reduceIte,sv,aa,h1,a.isLt,↓reduceDIte,su];ring
 . rw[sl hc,sl (fun h=>hc (ab.mpr h)),so]
lemma e2 {n a b c:Nat} (ab:a ^^^ b ^^^ c=1) :
   ae n 1*ae n a*ae n b*ae n c =
     b6 (ah n a b+ah n (a ^^^ b) c) • (1:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ):=by
 have h1:ae n a*ae n b*ae n c=b6 (ah n a b+ah n (a ^^^ b) c) • ae n 1:=by
   rw[b3 n a b,ql,b3 n (a ^^^ b) c,smul_smul,← e7,ab]
 calc ae n 1*ae n a*ae n b*ae n c
     = ae n 1*(ae n a*ae n b*ae n c):=by simp[Matrix.mul_assoc]
   _ = ae n 1*(b6 (ah n a b+ah n (a ^^^ b) c) • ae n 1):=by rw[h1]
   _ = b6 (ah n a b+ah n (a ^^^ b) c) • (ae n 1*ae n 1):=qo ..
   _ = _:=by rw[b8]
lemma mv (a b:Nat):(a ^^^ b) ^^^ (a ^^^ b ^^^ 1)=1:=by
 a1 qA;intro i
 s1[qQ];cases a.testBit i <;> cases b.testBit i <;> cases (1:Nat).testBit i <;> rfl
lemma o5 (a b:Nat):a ^^^ (a ^^^ b ^^^ 1) ^^^ b=1:=by
 a1 qA;intro i
 s1[qQ];cases a.testBit i <;> cases b.testBit i <;> cases (1:Nat).testBit i <;> rfl
lemma f8 (a b:Nat):a ^^^ (a ^^^ b ^^^ 1) ^^^ 1=b:=by
 a1 qA;intro i
 s1[qQ];cases a.testBit i <;> cases b.testBit i <;> cases (1:Nat).testBit i <;> rfl
lemma pA (b c:Nat):(b ^^^ c ^^^ 1) ^^^ (b ^^^ c)=1:=by
 a1 qA;intro i
 s1[qQ];cases b.testBit i <;> cases c.testBit i <;> cases (1:Nat).testBit i <;> rfl
lemma gU {n:Nat} (h1:1 < 4 ^ n) (y:Fin (4 ^ n)->ℝ) :
   aL n (id n) y=gE n y:=by
 let isComm (x:Nat):Prop:=x ≠ 0/\x ≠ 1/\ad n 1 x=false;let f6a (a b:Fin (4 ^ n)):ℝ :=
   let c:=a.val ^^^ b.val ^^^ 1;if isComm a.val/\isComm b.val/\b.val ≠ a.val/\b.val ≠ (a.val ^^^ 1)/\ad n a.val b.val=false then
     (if (ah n a.val b.val+ah n (a.val ^^^ b.val) c) % 4=0 then (1:ℝ) else -1) *
       y a*y b*y ⟨c,ay (ay a.isLt b.isLt) h1⟩
   else 0
 have hx:((ae n 1*aG n y*aG n y*aG n y).trace).re / (2 ^ n:ℝ) =
     ∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),f6a a b:=by
   have eq:(ae n 1*aG n y*aG n y*aG n y).trace =
       ∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),∑ c:Fin (4 ^ n),
         if isComm a.val/\isComm b.val/\isComm c.val then
           (y a:ℂ)*(y b:ℂ)*(y c:ℂ)*(ae n 1*ae n a.val*ae n b.val*ae n c.val).trace
         else 0:=by
     unfold aG;have hy:ae n 1*∑ a:Fin (4 ^ n),(if isComm a.val then (y a:ℂ) • ae n a.val else 0) =
         ∑ a:Fin (4 ^ n),ae n 1*(if isComm a.val then (y a:ℂ) • ae n a.val else 0) :=
       qO _ _ _
     rw[hy,qN,qN,qB];a1 qj rfl;intro a _;have hH:(ae n 1*if isComm a.val then (y a:ℂ) • ae n a.val else 0) *
         (∑ b:Fin (4 ^ n),if isComm b.val then (y b:ℂ) • ae n b.val else 0) =
         ∑ b:Fin (4 ^ n),(ae n 1*if isComm a.val then (y a:ℂ) • ae n a.val else 0) *
           (if isComm b.val then (y b:ℂ) • ae n b.val else 0) :=
       qO _ _ _
     rw[hH,qN,qB];a1 qj rfl;intro b _;rw[qO,qB];a1 qj rfl;intro c _;by_cases ha:isComm a.val
     . by_cases hb:isComm b.val
       . by_cases hc:isComm c.val
         . rw[sk ha,sk hb,sk hc,sk ⟨ha,hb,hc⟩]
           s1[qo,ql,Matrix.trace_smul,smul_eq_mul];ring
         . rw[sk ha,sk hb,sl hc,Matrix.mul_zero,rC,sl (fun h=>hc h.2.2)]
       . rw[sk ha,sl hb,Matrix.mul_zero,r8,rC,sl (fun h=>hb h.2.1)]
     . rw[sl ha,Matrix.mul_zero,r8,r8,rC,sl (fun h=>ha h.1)]
   rw[eq,rn];have b1:∀ a:Fin (4 ^ n),
       (∑ b:Fin (4 ^ n),∑ c:Fin (4 ^ n),
         if isComm a.val/\isComm b.val/\isComm c.val then
           (y a:ℂ)*(y b:ℂ)*(y c:ℂ)*(ae n 1*ae n a.val*ae n b.val*ae n c.val).trace
         else 0).re =
       ∑ b:Fin (4 ^ n),f6a a b*(2 ^ n:ℝ):=by
     intro a;rw[rn];a1 qj rfl;intro b _;let c0:Fin (4 ^ n):=⟨a.val ^^^ b.val ^^^ 1,ay (ay a.isLt b.isLt) h1⟩;have bm:a.val ^^^ b.val ^^^ c0.val=1:=mv a.val b.val;have b2:∑ c:Fin (4 ^ n),
         (if isComm a.val/\isComm b.val/\isComm c.val then
           (y a:ℂ)*(y b:ℂ)*(y c:ℂ)*(ae n 1*ae n a.val*ae n b.val*ae n c.val).trace
         else 0) =
         if isComm a.val/\isComm b.val/\b.val ≠ a.val/\b.val ≠ (a.val ^^^ 1) then
           (y a:ℂ)*(y b:ℂ)*(y c0:ℂ)*(b6 (ah n a.val b.val+ah n (a.val ^^^ b.val) c0.val)*(2 ^ n:ℂ))
         else 0:=by
       have fl:∀ c:Fin (4 ^ n),
           (if isComm a.val/\isComm b.val/\isComm c.val then
             (y a:ℂ)*(y b:ℂ)*(y c:ℂ)*(ae n 1*ae n a.val*ae n b.val*ae n c.val).trace
           else 0) =
           if c=c0 then
             if isComm a.val/\isComm b.val/\isComm c0.val then
               (y a:ℂ)*(y b:ℂ)*(y c0:ℂ)*(b6 (ah n a.val b.val+ah n (a.val ^^^ b.val) c0.val)*(2 ^ n:ℂ))
             else 0
           else 0:=by
         intro c;by_cases hcc:c=c0
         . subst hcc
           rw[sk rfl];by_cases ab:isComm a.val/\isComm b.val/\isComm c0.val
           . rw[sk ab,sk ab,e2 bm,Matrix.trace_smul,qR]
             simp[smul_eq_mul]
           . rw[sl ab,sl ab]
         . rw[sl hcc]
           by_cases ab:isComm a.val/\isComm b.val/\isComm c.val
           . rw[sk ab]
             have go:=jc n ⟨1,h1⟩ a b c;have hM:c.val ≠ 1 ^^^ a.val ^^^ b.val:=by
               intro heq;a1 hcc;a1 Fin.ext;dsimp [c0];rw[heq,qK,qI 1 (a.val ^^^ b.val)]
             rw[sl hM] at go;simp[go]
           . rw[sl ab]
       simp_rw [fl];rw[qL,sk (qk c0)];have ak:(isComm a.val/\isComm b.val/\isComm c0.val) ↔
           (isComm a.val/\isComm b.val/\b.val ≠ a.val/\b.val ≠ (a.val ^^^ 1)):=by
         constructor
         . rintro ⟨ha,hb,hc0⟩
           e1 ⟨ha,hb,?_,?_⟩
           . intro hba;a1 hc0.2.1;dsimp [c0];simp[hba]
           . intro k1;a1 hc0.1;dsimp [c0];rw[k1,← qK,qM,rc,qM]
         . rintro ⟨ha,hb,hba,k1⟩
           e1 ⟨ha,hb,?_,?_,?_⟩
           . intro h0;a1 k1
             have h1':a.val ^^^ b.val ^^^ 1=0:=h0;have:=sm (a.val ^^^ ·) h1';s1[← qK,qM,rc,rv] at this;have:=sm (· ^^^ 1) this;simp at this;x1 this
           . intro h1';x1 hba (ic a.val b.val h1').symm
           . dsimp [c0];rw[bn,bn,ha.2.2,hb.2.2,df];rfl
       by_cases hc:isComm a.val/\isComm b.val/\b.val ≠ a.val/\b.val ≠ (a.val ^^^ 1)
       . rw[sk (ak.mpr hc),sk hc]
       . rw[sl (fun h=>hc (ak.mp h)),sl hc]
     rw[b2];by_cases hc:isComm a.val/\isComm b.val/\b.val ≠ a.val/\b.val ≠ (a.val ^^^ 1)
     . rw[sk hc]
       have br:((y a:ℂ)*(y b:ℂ)*(y c0:ℂ) *
           (b6 (ah n a.val b.val+ah n (a.val ^^^ b.val) c0.val)*(2 ^ n:ℂ))).re =
           (b6 (ah n a.val b.val+ah n (a.val ^^^ b.val) c0.val)).re*(y a*y b*y c0*(2 ^ n:ℝ)):=by
         have hr:(y a:ℂ)*(y b:ℂ)*(y c0:ℂ) *
             (b6 (ah n a.val b.val+ah n (a.val ^^^ b.val) c0.val)*(2 ^ n:ℂ)) =
             (((y a*y b*y c0*(2 ^ n:ℝ):ℝ):ℂ))*b6 (ah n a.val b.val+ah n (a.val ^^^ b.val) c0.val):=by
           push_cast;ring
         rw[hr,sc];ring
       rw[br,oe];have ax:ad n (a.val ^^^ b.val) c0.val=false:=by
         dsimp [c0];have hN:ad n 1 (a.val ^^^ b.val)=false:=by
           rw[bn,hc.1.2.2,hc.2.1.2.2];rfl
         x1 eE n (a.val ^^^ b.val) hN
       have hd:=bE n (a.val ^^^ b.val) c0.val ax;cases hs:ad n a.val b.val
       . have ab:isComm a.val/\isComm b.val/\b.val ≠ a.val/\b.val ≠ (a.val ^^^ 1)/\ad n a.val b.val=false :=
           ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2,hs⟩
         dsimp only [f6a];rw[sk ab];dsimp only [c0] at hd ⊢;have hf:=bE n a.val b.val hs;have bs:(ah n a.val b.val+ah n (a.val ^^^ b.val) (a.val ^^^ b.val ^^^ 1)) % 4=0 ∨
             (ah n a.val b.val+ah n (a.val ^^^ b.val) (a.val ^^^ b.val ^^^ 1)) % 4=2:=by
           rcases hf with h1' | h1' <;> rcases hd with h2' | h2' <;> omega
         rcases bs with h0 | h2
         . simp[h0]
         . simp[h2]
       . have ab:¬(isComm a.val/\isComm b.val/\b.val ≠ a.val/\b.val ≠ (a.val ^^^ 1)/\ad n a.val b.val=false):=by
           simp[hs]
         s1[f6a,ab,↓reduceIte,sp];have c2:=cP n a.val b.val hs;have hg:(ah n a.val b.val+ah n (a.val ^^^ b.val) c0.val) % 4 ≠ 0:=by
           rcases c2 with h1' | h1' <;> rcases hd with h2' | h2' <;> omega
         have bc:(ah n a.val b.val+ah n (a.val ^^^ b.val) c0.val) % 4 ≠ 2:=by
           rcases c2 with h1' | h1' <;> rcases hd with h2' | h2' <;> omega
         simp[hg,bc]
     . rw[sl hc,rq]
       have ab:¬(isComm a.val/\isComm b.val/\b.val ≠ a.val/\b.val ≠ (a.val ^^^ 1)/\ad n a.val b.val=false) :=
         fun h=>hc ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
       simp[f6a,ab]
   rw[qj rfl (fun a _=>b1 a)];have hi:∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),f6a a b*(2 ^ n:ℝ) =
       (∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),f6a a b)*(2 ^ n:ℝ):=by
     rw[qz];a1 qj rfl;intro a _;rw[qz]
   rw[hi,mul_div_cancel_right₀ _ (by p1)]
 have az:∀ a b:Nat,ad n 1 a=false->ad n 1 b=false->ad n a b=false ->
     (ah n a b+ah n (a ^^^ b) (a ^^^ b ^^^ 1)) % 4 =
     (ah n b a+ah n (b ^^^ a) (b ^^^ a ^^^ 1)) % 4:=by
   intro a b _ _ hs;rw[qI b a];have:=cI n a b hs;omega
 have a0:∀ a b:Nat,ad n 1 a=false->ad n 1 b=false->ad n a b=false ->
     (ah n a (a ^^^ b ^^^ 1)+ah n (a ^^^ (a ^^^ b ^^^ 1)) b) % 4 =
     (ah n a b+ah n (a ^^^ b) (a ^^^ b ^^^ 1)) % 4:=by
   intro a b ha hb hs;set c:=a ^^^ b ^^^ 1;have da:a ^^^ b ^^^ c=1:=mv a b;have db:a ^^^ c ^^^ b=1:=o5 a b;have bi:ad n b c=false:=by
     dsimp [c];rw[bn,bn,bG n b a,hs,df,bG n b 1,hb];rfl
   have hj:ae n b*ae n c=ae n c*ae n b:=by
     have h:=bN n b c;simp[bi] at h;x1 h
   have bx:ae n 1*ae n a*ae n c*ae n b =
       ae n 1*ae n a*ae n b*ae n c:=by
     calc ae n 1*ae n a*ae n c*ae n b
         = (ae n 1*ae n a)*(ae n c*ae n b):=by simp[Matrix.mul_assoc]
       _ = (ae n 1*ae n a)*(ae n b*ae n c):=by rw[hj]
       _ = _:=by simp[Matrix.mul_assoc]
   rw[e2 db,e2 da] at bx;have dp:=sm Matrix.trace bx;s1[Matrix.trace_smul,qR,smul_eq_mul,Fintype.card_fin,rh,qS] at dp;have hP:(2 ^ n:ℂ) ≠ 0:=pow_ne_zero n (by n1);have hS:=mul_right_cancel₀ hP dp;unfold b6 at hS;have h1':=qp (ah n a c+ah n (a ^^^ c) b) (by d1:0 < 4)
   have h2':=qp (ah n a b+ah n (a ^^^ b) c) (by d1:0 < 4);interval_cases hA:((ah n a c+ah n (a ^^^ c) b) % 4) <;>
   interval_cases hB:((ah n a b+ah n (a ^^^ b) c) % 4) <;>
     first | rfl | (exfalso;simp_all;try norm_num at hS;try (have:=sm Complex.im hS;norm_num at this))
 have ds:aL n (id n) y =
     ∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),
       if a.val < b.val/\b.val < (a.val ^^^ b.val ^^^ 1) then f6a a b else 0:=by
   unfold id;rw[cY];a1 qj rfl;intro a _;a1 qj rfl;intro b _;by_cases hord:a.val < b.val/\b.val < (a.val ^^^ b.val ^^^ 1)
   . rw[sk hord]
     by_cases hc:2<=a.val/\ad n 1 a.val=false/\ad n 1 b.val=false/\ad n a.val b.val=false
     . have a2:2<=a.val/\a.val < b.val/\b.val < (a.val ^^^ b.val ^^^ 1)/\ad n 1 a.val=false /\
           ad n 1 b.val=false/\ad n a.val b.val=false:=⟨hc.1,hord.1,hord.2,hc.2.1,hc.2.2.1,hc.2.2.2⟩
       have hk:b.val ≠ a.val ^^^ 1:=by
         intro k1;have:a.val ^^^ b.val ^^^ 1=0:=by rw[k1,← qK,qM,rc,qM]
         omega
       have cp:isComm a.val/\isComm b.val/\b.val ≠ a.val/\b.val ≠ (a.val ^^^ 1)/\ad n a.val b.val=false :=
         ⟨⟨by o1,by o1,hc.2.1⟩,⟨by o1,by o1,hc.2.2.1⟩,by o1,hk,hc.2.2.2⟩
       dsimp only;rw[sk a2];dsimp only [f6a];rw[sk cp];s1[aa,a.isLt,b.isLt,ay (ay a.isLt b.isLt) h1,↓reduceDIte,su];by_cases hp:(ah n a.val b.val+ah n (a.val ^^^ b.val) (a.val ^^^ b.val ^^^ 1)) % 4=0
       . simp[hp];ring
       . have hV:((ah n a.val b.val+ah n (a.val ^^^ b.val) (a.val ^^^ b.val ^^^ 1)) % 4 == 0)=false :=
           beq_false_of_ne hp
         simp[hp,hV];ring
     . have a2:¬(2<=a.val/\a.val < b.val/\b.val < (a.val ^^^ b.val ^^^ 1)/\ad n 1 a.val=false /\
           ad n 1 b.val=false/\ad n a.val b.val=false):=fun h=>hc ⟨h.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
       have cp:¬(isComm a.val/\isComm b.val/\b.val ≠ a.val/\b.val ≠ (a.val ^^^ 1)/\ad n a.val b.val=false) :=
         fun h=>hc ⟨by o1,h.1.2.2,h.2.1.2.2,h.2.2.2.2⟩
       dsimp only [f6a];rw[sl a2,sl cp]
   . rw[sl hord]
     have a2:¬(2<=a.val/\a.val < b.val/\b.val < (a.val ^^^ b.val ^^^ 1)/\ad n 1 a.val=false /\
         ad n 1 b.val=false/\ad n a.val b.val=false):=fun h=>hord ⟨h.2.1,h.2.2.1⟩
     dsimp only;rw[sl a2]
 have bz:∀ a b:Fin (4 ^ n),f6a b a=f6a a b:=by
   intro a b;unfold f6a;have ak:(isComm b.val/\isComm a.val/\a.val ≠ b.val/\a.val ≠ (b.val ^^^ 1)/\ad n b.val a.val=false) ↔
       (isComm a.val/\isComm b.val/\b.val ≠ a.val/\b.val ≠ (a.val ^^^ 1)/\ad n a.val b.val=false):=by
     rw[bG];have cs:a.val ≠ b.val ^^^ 1 ↔ b.val ≠ a.val ^^^ 1:=by
       constructor <;> intro h heq <;> a1 h <;> (have:=sm (· ^^^ 1) heq;simp at this;x1 this.symm)
     rw[cs];constructor <;> rintro ⟨h1',h2',h3',h4',h5'⟩ <;> x1 ⟨h2',h1',Ne.symm h3',h4',h5'⟩
   by_cases h:isComm a.val/\isComm b.val/\b.val ≠ a.val/\b.val ≠ (a.val ^^^ 1)/\ad n a.val b.val=false
   . rw[sk (ak.mpr h),sk h,az b.val a.val h.2.1.2.2 h.1.2.2 (by rw[bG];x1 h.2.2.2.2)]
     have bk:(⟨b.val ^^^ a.val ^^^ 1,ay (ay b.isLt a.isLt) h1⟩:Fin (4 ^ n)) =
         ⟨a.val ^^^ b.val ^^^ 1,ay (ay a.isLt b.isLt) h1⟩ :=
       Fin.ext (by change b.val ^^^ a.val ^^^ 1=a.val ^^^ b.val ^^^ 1;rw[qI b.val a.val])
     rw[bk];ring
   . rw[sl (fun hh=>h (ak.mp hh)),sl h]
 have c1:∀ a b:Fin (4 ^ n),
     f6a a ⟨a.val ^^^ b.val ^^^ 1,ay (ay a.isLt b.isLt) h1⟩=f6a a b:=by
   intro a b;unfold f6a;set c:=a.val ^^^ b.val ^^^ 1;have cs:a.val ^^^ c ^^^ 1=b.val:=f8 a.val b.val;have ak:(isComm a.val/\isComm c/\c ≠ a.val/\c ≠ (a.val ^^^ 1)/\ad n a.val c=false) ↔
       (isComm a.val/\isComm b.val/\b.val ≠ a.val/\b.val ≠ (a.val ^^^ 1)/\ad n a.val b.val=false):=by
     constructor
     . rintro ⟨ha,hc,hca,hcx,hq⟩
       have hl:ad n 1 b.val=false:=by
         rw[← cs,bn,bn,ha.2.2,hc.2.2,df];rfl
       have hm:ad n a.val b.val=false:=by
         rw[← cs,bn,bn,df,hq,bG n a.val 1,ha.2.2];rfl
       e1 ⟨ha,⟨?_,?_,hl⟩,?_,?_,hm⟩
       . intro hb0;a1 hcx;dsimp [c];simp[hb0]
       . intro hb1;a1 hca;dsimp [c];rw[hb1,qK,qM,rv]
       . intro hba;a1 hc.2.1;dsimp [c];simp[hba]
       . intro k1;a1 hc.1;dsimp [c];rw[k1,← qK,qM,rc,qM]
     . rintro ⟨ha,hb,hba,k1,hm⟩
       have hn:ad n 1 c=false:=by
         dsimp [c];rw[bn,bn,ha.2.2,hb.2.2,df];rfl
       have hq:ad n a.val c=false:=by
         dsimp [c];rw[bn,bn,df,hm,bG n a.val 1,ha.2.2];rfl
       e1 ⟨ha,⟨?_,?_,hn⟩,?_,?_,hq⟩
       . intro hc0;a1 k1
         have:=sm (a.val ^^^ ·) hc0;s1[c,← qK,qM,rc,rv] at this
         have:=sm (· ^^^ 1) this;simp at this;x1 this
       . intro a2;a1 hba
         have:=sm (· ^^^ 1) a2;s1[c,qK,qM,rv] at this
         have:=sm (a.val ^^^ ·) this;simp at this;x1 this
       . intro hca;a1 hb.2.1
         have:=sm (a.val ^^^ ·) hca;s1[c,← qK,qM,rc] at this
         have:=sm (· ^^^ 1) this;simp at this;x1 this
       . intro hcx;a1 hb.1
         have:=sm (· ^^^ 1) hcx;s1[c,qK,qM,rv] at this
         have:=sm (a.val ^^^ ·) this;simp at this;x1 sm Fin.val this
   by_cases h:isComm a.val/\isComm b.val/\b.val ≠ a.val/\b.val ≠ (a.val ^^^ 1)/\ad n a.val b.val=false
   . rw[sk (ak.mpr h),sk h]
     have bk:(⟨a.val ^^^ c ^^^ 1,ay (ay a.isLt (ay (ay a.isLt b.isLt) h1)) h1⟩:Fin (4 ^ n))=b :=
       Fin.ext cs
     have hY:=a0 a.val b.val h.1.2.2 h.2.1.2.2 h.2.2.2.2;have ht:(ah n a.val c+ah n (a.val ^^^ c) (a.val ^^^ c ^^^ 1)) % 4 =
         (ah n a.val b.val+ah n (a.val ^^^ b.val) c) % 4:=by
       rw[cs];x1 hY
     rw[ht,bk];ring
   . rw[sl (fun hh=>h (ak.mp hh)),sl h]
 let S:ℝ:=∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),if a.val < b.val/\b.val < (a.val ^^^ b.val ^^^ 1) then f6a a b else 0
 let du:Fin (4 ^ n) × Fin (4 ^ n) ≃ Fin (4 ^ n) × Fin (4 ^ n) :=
   { toFun:=fun p=>(p.2,p.1),invFun:=fun p=>(p.2,p.1),left_inv:=fun _=>rfl,right_inv:=fun _=>rfl }
 let hu:Fin (4 ^ n) × Fin (4 ^ n) ≃ Fin (4 ^ n) × Fin (4 ^ n) :=
   { toFun:=fun p=>(p.1,⟨p.1.val ^^^ p.2.val ^^^ 1,ay (ay p.1.isLt p.2.isLt) h1⟩)
     invFun:=fun p=>(p.1,⟨p.1.val ^^^ p.2.val ^^^ 1,ay (ay p.1.isLt p.2.isLt) h1⟩)
     left_inv:=fun p=>Prod.ext rfl (Fin.ext (f8 p.1.val p.2.val))
     right_inv:=fun p=>Prod.ext rfl (Fin.ext (f8 p.1.val p.2.val)) }
 have b0:S=∑ p:Fin (4 ^ n) × Fin (4 ^ n),
     if p.1.val < p.2.val/\p.2.val < (p.1.val ^^^ p.2.val ^^^ 1) then f6a p.1 p.2 else 0 :=
   (Fintype.sum_prod_type (fun p:Fin (4 ^ n) × Fin (4 ^ n) =>
     if p.1.val < p.2.val/\p.2.val < (p.1.val ^^^ p.2.val ^^^ 1) then f6a p.1 p.2 else 0)).symm
 have h6:(∑ p:Fin (4 ^ n) × Fin (4 ^ n),
     if p.1.val < (p.1.val ^^^ p.2.val ^^^ 1)/\(p.1.val ^^^ p.2.val ^^^ 1) < p.2.val then f6a p.1 p.2 else 0)=S:=by
   rw[b0];e1 Fintype.sum_equiv hu _ _ fun p=>?_;dsimp only [hu,Equiv.coe_fn_mk];rw[c1,f8]
 have h7:(∑ p:Fin (4 ^ n) × Fin (4 ^ n),
     if p.2.val < p.1.val/\p.1.val < (p.1.val ^^^ p.2.val ^^^ 1) then f6a p.1 p.2 else 0)=S:=by
   rw[b0];e1 Fintype.sum_equiv du _ _ fun p=>?_;dsimp only [du,Equiv.coe_fn_mk];rw[bz,qI p.2.val p.1.val]
 have h8:(∑ p:Fin (4 ^ n) × Fin (4 ^ n),
     if p.2.val < (p.1.val ^^^ p.2.val ^^^ 1)/\(p.1.val ^^^ p.2.val ^^^ 1) < p.1.val then f6a p.1 p.2 else 0)=S:=by
   rw[← h6];e1 Fintype.sum_equiv du _ _ fun p=>?_;dsimp only [du,Equiv.coe_fn_mk];rw[bz,qI p.2.val p.1.val]
 have ih:(∑ p:Fin (4 ^ n) × Fin (4 ^ n),
     if (p.1.val ^^^ p.2.val ^^^ 1) < p.1.val/\p.1.val < p.2.val then f6a p.1 p.2 else 0)=S:=by
   rw[← h7];e1 Fintype.sum_equiv hu _ _ fun p=>?_;dsimp only [hu,Equiv.coe_fn_mk];rw[c1,f8]
 have it:(∑ p:Fin (4 ^ n) × Fin (4 ^ n),
     if (p.1.val ^^^ p.2.val ^^^ 1) < p.2.val/\p.2.val < p.1.val then f6a p.1 p.2 else 0)=S:=by
   rw[← ih];e1 Fintype.sum_equiv du _ _ fun p=>?_;dsimp only [du,Equiv.coe_fn_mk];rw[bz,qI p.2.val p.1.val]
 have j0:∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),f6a a b=6*S:=by
   rw[show (∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),f6a a b) =
       ∑ p:Fin (4 ^ n) × Fin (4 ^ n),f6a p.1 p.2 from
     (Fintype.sum_prod_type (fun p:Fin (4 ^ n) × Fin (4 ^ n)=>f6a p.1 p.2)).symm]
   have dv:∀ p:Fin (4 ^ n) × Fin (4 ^ n),f6a p.1 p.2 =
       (if p.1.val < p.2.val/\p.2.val < (p.1.val ^^^ p.2.val ^^^ 1) then f6a p.1 p.2 else 0) +
       (if p.1.val < (p.1.val ^^^ p.2.val ^^^ 1)/\(p.1.val ^^^ p.2.val ^^^ 1) < p.2.val then f6a p.1 p.2 else 0) +
       (if p.2.val < p.1.val/\p.1.val < (p.1.val ^^^ p.2.val ^^^ 1) then f6a p.1 p.2 else 0) +
       (if p.2.val < (p.1.val ^^^ p.2.val ^^^ 1)/\(p.1.val ^^^ p.2.val ^^^ 1) < p.1.val then f6a p.1 p.2 else 0) +
       (if (p.1.val ^^^ p.2.val ^^^ 1) < p.1.val/\p.1.val < p.2.val then f6a p.1 p.2 else 0) +
       (if (p.1.val ^^^ p.2.val ^^^ 1) < p.2.val/\p.2.val < p.1.val then f6a p.1 p.2 else 0):=by
     intro p;by_cases hbase:isComm p.1.val/\isComm p.2.val/\p.2.val ≠ p.1.val/\p.2.val ≠ (p.1.val ^^^ 1)/\ad n p.1.val p.2.val=false
     . have hv:p.1.val ≠ p.2.val:=Ne.symm hbase.2.2.1
       have bc:p.1.val ≠ p.1.val ^^^ p.2.val ^^^ 1:=fun h=>hbase.2.1.2.1 (iw p.2.val p.1.val (by rw[qI p.2.val p.1.val];x1 h));have hw:p.2.val ≠ p.1.val ^^^ p.2.val ^^^ 1:=fun h=>hbase.1.2.1 (iw p.1.val p.2.val h);x1 gp p.1.val p.2.val (p.1.val ^^^ p.2.val ^^^ 1) (f6a p.1 p.2) hv bc hw
     . have hz:f6a p.1 p.2=0:=by dsimp only [f6a];rw[sl hbase]
       simp[hz]
   rw[qj rfl (fun p _=>dv p)];s1[qn];rw[← b0,h6,h7,h8,ih,it];ring
 rw[ds];unfold gE;rw[show ((ae n 1*aG n y*aG n y*aG n y).trace).re / (6*(2 ^ n:ℝ)) =
       (((ae n 1*aG n y*aG n y*aG n y).trace).re / (2 ^ n:ℝ)) / 6 by ring,
     hx,j0]
 ring
lemma eL {n:Nat} (h1:1 < 4 ^ n) (y:Fin (4 ^ n)->ℝ) :
   aL n (cQ n) y=f0 n y:=by
 let isComm (x:Nat):Prop:=x ≠ 0/\x ≠ 1/\ad n 1 x=false;let f6b (b c:Fin (4 ^ n)):ℝ :=
   let a:=b.val ^^^ c.val ^^^ 1;if b.val ≠ c.val/\ad n 1 b.val=true/\ad n 1 c.val=true/\ad n b.val c.val=false then
     (if (ah n a (b.val ^^^ c.val)+ah n b.val c.val) % 4=0 then (1:ℝ) else -1) *
       y ⟨a,ay (ay b.isLt c.isLt) h1⟩*y b*y c
   else 0
 have eq:((ae n 1*aG n y*bo n y*bo n y).trace).re / (2 ^ n:ℝ) =
     ∑ b:Fin (4 ^ n),∑ c:Fin (4 ^ n),f6b b c:=by
   have ca:(ae n 1*aG n y*bo n y*bo n y).trace =
       ∑ b:Fin (4 ^ n),∑ c:Fin (4 ^ n),∑ a:Fin (4 ^ n),
         if isComm a.val/\ad n 1 b.val=true/\ad n 1 c.val=true then
           (y a:ℂ)*(y b:ℂ)*(y c:ℂ)*(ae n 1*ae n a.val*ae n b.val*ae n c.val).trace
         else 0:=by
     unfold aG bo;have fl:ae n 1*∑ a:Fin (4 ^ n),(if isComm a.val then (y a:ℂ) • ae n a.val else 0) =
         ∑ a:Fin (4 ^ n),ae n 1*(if isComm a.val then (y a:ℂ) • ae n a.val else 0) :=
       qO _ _ _
     rw[fl,qN,qN,qB];have bz:(∑ a:Fin (4 ^ n),
         ((ae n 1*if isComm a.val then (y a:ℂ) • ae n a.val else 0) *
           (∑ b:Fin (4 ^ n),if ad n 1 b.val=true then (y b:ℂ) • ae n b.val else 0) *
           (∑ c:Fin (4 ^ n),if ad n 1 c.val=true then (y c:ℂ) • ae n c.val else 0)).trace) =
         ∑ a:Fin (4 ^ n),∑ b:Fin (4 ^ n),∑ c:Fin (4 ^ n),
           if isComm a.val/\ad n 1 b.val=true/\ad n 1 c.val=true then
             (y a:ℂ)*(y b:ℂ)*(y c:ℂ)*(ae n 1*ae n a.val*ae n b.val*ae n c.val).trace
           else 0:=by
       a1 qj rfl;intro a _
       have go:(ae n 1*if isComm a.val then (y a:ℂ) • ae n a.val else 0) *
           (∑ b:Fin (4 ^ n),if ad n 1 b.val=true then (y b:ℂ) • ae n b.val else 0) =
           ∑ b:Fin (4 ^ n),(ae n 1*if isComm a.val then (y a:ℂ) • ae n a.val else 0) *
             (if ad n 1 b.val=true then (y b:ℂ) • ae n b.val else 0) :=
         qO _ _ _
       rw[go,qN,qB];a1 qj rfl;intro b _;rw[qO,qB];a1 qj rfl;intro c _;by_cases ha:isComm a.val <;> by_cases hb:ad n 1 b.val=true <;> by_cases hc:ad n 1 c.val=true
       . s1[ha,hb,hc,and_self,↓reduceIte,qo,ql,Matrix.trace_smul,smul_eq_mul];ring
       all_goals (simp[ha,hb,hc])
     rw[bz,qJ];a1 qj rfl;intro b _;x1 qJ
   rw[ca,rn];have bi:∀ b:Fin (4 ^ n),
       (∑ c:Fin (4 ^ n),∑ a:Fin (4 ^ n),
         if isComm a.val/\ad n 1 b.val=true/\ad n 1 c.val=true then
           (y a:ℂ)*(y b:ℂ)*(y c:ℂ)*(ae n 1*ae n a.val*ae n b.val*ae n c.val).trace
         else 0).re =
       ∑ c:Fin (4 ^ n),f6b b c*(2 ^ n:ℝ):=by
     intro b;rw[rn];a1 qj rfl;intro c _;let a0:Fin (4 ^ n):=⟨b.val ^^^ c.val ^^^ 1,ay (ay b.isLt c.isLt) h1⟩;have b0:ae n 1*ae n a0.val*ae n b.val*ae n c.val =
         b6 (ah n a0.val (b.val ^^^ c.val)+ah n b.val c.val) •
           (1:Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ):=by
       have bk:ae n b.val*ae n c.val=b6 (ah n b.val c.val) • ae n (b.val ^^^ c.val) :=
         b3 n b.val c.val
       have cp:ae n a0.val*ae n (b.val ^^^ c.val) =
           b6 (ah n a0.val (b.val ^^^ c.val)) • ae n 1:=by
         rw[b3 n a0.val (b.val ^^^ c.val)];have hd:a0.val ^^^ (b.val ^^^ c.val)=1:=pA b.val c.val;rw[hd]
       calc ae n 1*ae n a0.val*ae n b.val*ae n c.val
           = ae n 1*(ae n a0.val*(ae n b.val*ae n c.val)):=by simp[Matrix.mul_assoc]
         _ = ae n 1*(b6 (ah n b.val c.val) • (ae n a0.val*ae n (b.val ^^^ c.val))):=by
             rw[bk,qo]
         _ = b6 (ah n a0.val (b.val ^^^ c.val)+ah n b.val c.val) • (ae n 1*ae n 1):=by
             rw[cp,smul_smul,qo,← e7,add_comm]
         _ = _:=by rw[b8]
     have bm:∑ a:Fin (4 ^ n),
         (if isComm a.val/\ad n 1 b.val=true/\ad n 1 c.val=true then
           (y a:ℂ)*(y b:ℂ)*(y c:ℂ)*(ae n 1*ae n a.val*ae n b.val*ae n c.val).trace
         else 0) =
         if isComm a0.val/\ad n 1 b.val=true/\ad n 1 c.val=true then
           (y a0:ℂ)*(y b:ℂ)*(y c:ℂ) *
             (b6 (ah n a0.val (b.val ^^^ c.val)+ah n b.val c.val)*(2 ^ n:ℂ))
         else 0:=by
       have cs:∀ a:Fin (4 ^ n),
           (if isComm a.val/\ad n 1 b.val=true/\ad n 1 c.val=true then
             (y a:ℂ)*(y b:ℂ)*(y c:ℂ)*(ae n 1*ae n a.val*ae n b.val*ae n c.val).trace
           else 0) =
           if a=a0 then
             if isComm a0.val/\ad n 1 b.val=true/\ad n 1 c.val=true then
               (y a0:ℂ)*(y b:ℂ)*(y c:ℂ) *
                 (b6 (ah n a0.val (b.val ^^^ c.val)+ah n b.val c.val)*(2 ^ n:ℂ))
             else 0
           else 0:=by
         intro a;by_cases haa:a=a0
         . subst haa
           rw[sk rfl];by_cases hc:isComm a0.val/\ad n 1 b.val=true/\ad n 1 c.val=true
           . rw[sk hc,sk hc,b0,Matrix.trace_smul,qR];simp[smul_eq_mul]
           . rw[sl hc,sl hc]
         . rw[sl haa]
           by_cases hc:isComm a.val/\ad n 1 b.val=true/\ad n 1 c.val=true
           . rw[sk hc]
             have c0:=jc n ⟨1,h1⟩ a b c;have hf:c.val ≠ 1 ^^^ a.val ^^^ b.val:=by
               intro ht;a1 haa;a1 Fin.ext;change a.val=b.val ^^^ c.val ^^^ 1;rw[ht];a1 qA;intro i;s1[qQ];cases a.val.testBit i <;> cases b.val.testBit i <;> cases (1:Nat).testBit i <;> rfl
             rw[sl hf] at c0;simp[c0]
           . rw[sl hc]
       simp_rw [cs];rw[qL,sk (qk a0)]
     rw[bm];by_cases hc:isComm a0.val/\ad n 1 b.val=true/\ad n 1 c.val=true
     . rw[sk hc]
       have az:((y a0:ℂ)*(y b:ℂ)*(y c:ℂ) *
           (b6 (ah n a0.val (b.val ^^^ c.val)+ah n b.val c.val)*(2 ^ n:ℂ))).re =
           (b6 (ah n a0.val (b.val ^^^ c.val)+ah n b.val c.val)).re*(y a0*y b*y c*(2 ^ n:ℝ)):=by
         have hr:(y a0:ℂ)*(y b:ℂ)*(y c:ℂ) *
             (b6 (ah n a0.val (b.val ^^^ c.val)+ah n b.val c.val)*(2 ^ n:ℂ)) =
             (((y a0*y b*y c*(2 ^ n:ℝ):ℝ):ℂ))*b6 (ah n a0.val (b.val ^^^ c.val)+ah n b.val c.val):=by
           push_cast;ring
         rw[hr,sc];ring
       rw[az,oe];have ak:ad n a0.val (b.val ^^^ c.val)=false:=by
         have bk:b.val ^^^ c.val=a0.val ^^^ 1:=by
           dsimp [a0];rw[qK,qM,rv]
         rw[bk];x1 eE n a0.val hc.1.2.2
       have c1:=bE n a0.val (b.val ^^^ c.val) ak;have br:b.val ≠ c.val:=by
         intro ht;a1 hc.1.2.1;dsimp [a0];simp[ht]
       cases hs:ad n b.val c.val
       . have ab:b.val ≠ c.val/\ad n 1 b.val=true/\ad n 1 c.val=true/\ad n b.val c.val=false :=
           ⟨br,hc.2.1,hc.2.2,hs⟩
         dsimp only [f6b];rw[sk ab];dsimp only [a0] at c1 ⊢;have c2:=bE n b.val c.val hs;have a2:(ah n (b.val ^^^ c.val ^^^ 1) (b.val ^^^ c.val)+ah n b.val c.val) % 4=0 ∨
             (ah n (b.val ^^^ c.val ^^^ 1) (b.val ^^^ c.val)+ah n b.val c.val) % 4=2:=by
           rcases c1 with h1' | h1' <;> rcases c2 with h2' | h2' <;> omega
         rcases a2 with h0 | h2
         . simp[h0]
         . simp[h2]
       . have ab:¬(b.val ≠ c.val/\ad n 1 b.val=true/\ad n 1 c.val=true/\ad n b.val c.val=false):=by
           simp[hs]
         s1[f6b,ab,↓reduceIte,sp];have b1:=cP n b.val c.val hs;have da:(ah n a0.val (b.val ^^^ c.val)+ah n b.val c.val) % 4 ≠ 0:=by
           rcases c1 with h1' | h1' <;> rcases b1 with h2' | h2' <;> omega
         have db:(ah n a0.val (b.val ^^^ c.val)+ah n b.val c.val) % 4 ≠ 2:=by
           rcases c1 with h1' | h1' <;> rcases b1 with h2' | h2' <;> omega
         simp[da,db]
     . rw[sl hc,rq]
       have ab:¬(b.val ≠ c.val/\ad n 1 b.val=true/\ad n 1 c.val=true/\ad n b.val c.val=false):=by
         rintro ⟨br,hsb,hsc,hsbc⟩
         a1 hc
         e1 ⟨⟨?_,?_,?_⟩,hsb,hsc⟩
         . intro ha0_0
           have hg:c.val=b.val ^^^ 1:=by
             have h0':b.val ^^^ c.val ^^^ 1=0:=ha0_0;have:=sm (b.val ^^^ ·) h0';s1[← qK,qM,rc,rv] at this;have:=sm (· ^^^ 1) this;simp at this;x1 this
           rw[hg,qI b.val 1,bX,bG,hsb] at hsbc;cases hsbc
         . intro ha0_1;x1 br (ic b.val c.val ha0_1)
         . dsimp [a0];rw[bn,bn,hsb,hsc,df];rfl
       simp[f6b,ab]
   rw[qj rfl (fun b _=>bi b)];have dp:∑ b:Fin (4 ^ n),∑ c:Fin (4 ^ n),f6b b c*(2 ^ n:ℝ) =
       (∑ b:Fin (4 ^ n),∑ c:Fin (4 ^ n),f6b b c)*(2 ^ n:ℝ):=by
     rw[qz];a1 qj rfl;intro b _;rw[qz]
   rw[dp,mul_div_cancel_right₀ _ (by p1)]
 have bc:∀ b c:Fin (4 ^ n),f6b c b=f6b b c:=by
   intro b c;unfold f6b;have ds:(c.val ≠ b.val/\ad n 1 c.val=true/\ad n 1 b.val=true/\ad n c.val b.val=false) ↔
       (b.val ≠ c.val/\ad n 1 b.val=true/\ad n 1 c.val=true/\ad n b.val c.val=false):=by
     rw[bG n c.val b.val];constructor <;> rintro ⟨h1',h2',h3',h4'⟩ <;> x1 ⟨Ne.symm h1',h3',h2',h4'⟩
   by_cases h:b.val ≠ c.val/\ad n 1 b.val=true/\ad n 1 c.val=true/\ad n b.val c.val=false
   . rw[sk (ds.mpr h),sk h]
     have hj:c.val ^^^ b.val=b.val ^^^ c.val:=qI c.val b.val;have hk:=cI n c.val b.val (by rw[bG];x1 h.2.2.2);have du:(ah n (c.val ^^^ b.val ^^^ 1) (c.val ^^^ b.val)+ah n c.val b.val) % 4 =
         (ah n (b.val ^^^ c.val ^^^ 1) (b.val ^^^ c.val)+ah n b.val c.val) % 4:=by
       rw[hj];omega
     have dv:(⟨c.val ^^^ b.val ^^^ 1,ay (ay c.isLt b.isLt) h1⟩:Fin (4 ^ n)) =
         ⟨b.val ^^^ c.val ^^^ 1,ay (ay b.isLt c.isLt) h1⟩ :=
       Fin.ext (by change c.val ^^^ b.val ^^^ 1=b.val ^^^ c.val ^^^ 1;rw[hj])
     rw[du,dv];ring
   . rw[sl (fun hh=>h (ds.mp hh)),sl h]
 have b2:aL n (cQ n) y =
     ∑ b:Fin (4 ^ n),∑ c:Fin (4 ^ n),if b.val < c.val then f6b b c else 0:=by
   unfold cQ;rw[cY];a1 qj rfl;intro b _;a1 qj rfl;intro c _;by_cases hlt:b.val < c.val
   . rw[sk hlt]
     by_cases hc:ad n 1 b.val=true/\ad n 1 c.val=true/\ad n b.val c.val=false
     . have ax:b.val < c.val/\ad n 1 b.val=true/\ad n 1 c.val=true/\ad n b.val c.val=false :=
         ⟨hlt,hc.1,hc.2.1,hc.2.2⟩
       have bs:b.val ≠ c.val/\ad n 1 b.val=true/\ad n 1 c.val=true/\ad n b.val c.val=false :=
         ⟨by o1,hc.1,hc.2.1,hc.2.2⟩
       dsimp only;rw[sk ax];dsimp only [f6b];rw[sk bs];s1[fS,aa,b.isLt,c.isLt,
         ay (ay b.isLt c.isLt) h1,↓reduceDIte,su]
       by_cases hp:(ah n (b.val ^^^ c.val ^^^ 1) (b.val ^^^ c.val)+ah n b.val c.val) % 4=0
       . simp[hp];ring
       . have hl:((ah n (b.val ^^^ c.val ^^^ 1) (b.val ^^^ c.val)+ah n b.val c.val) % 4 == 0)=false :=
           beq_false_of_ne hp
         simp[hp,hl];ring
     . have ax:¬(b.val < c.val/\ad n 1 b.val=true/\ad n 1 c.val=true/\ad n b.val c.val=false) :=
         fun h=>hc ⟨h.2.1,h.2.2.1,h.2.2.2⟩
       have bs:¬(b.val ≠ c.val/\ad n 1 b.val=true/\ad n 1 c.val=true/\ad n b.val c.val=false) :=
         fun h=>hc ⟨h.2.1,h.2.2.1,h.2.2.2⟩
       dsimp only [f6b];rw[sl ax,sl bs]
   . rw[sl hlt]
     have ax:¬(b.val < c.val/\ad n 1 b.val=true/\ad n 1 c.val=true/\ad n b.val c.val=false) :=
       fun h=>hlt h.1
     dsimp only;rw[sl ax]
 have hm:∑ b:Fin (4 ^ n),∑ c:Fin (4 ^ n),f6b b c =
     2*∑ b:Fin (4 ^ n),∑ c:Fin (4 ^ n),if b.val < c.val then f6b b c else 0:=by
   have hn:(∑ b:Fin (4 ^ n),∑ c:Fin (4 ^ n),if c.val < b.val then f6b b c else 0) =
       ∑ b:Fin (4 ^ n),∑ c:Fin (4 ^ n),if b.val < c.val then f6b b c else 0:=by
     rw[qJ];a1 qj rfl;intro b _;a1 qj rfl;intro c _;rw[bc c b]
   have bx:∑ b:Fin (4 ^ n),∑ c:Fin (4 ^ n),f6b b c =
       (∑ b:Fin (4 ^ n),∑ c:Fin (4 ^ n),if b.val < c.val then f6b b c else 0) +
       (∑ b:Fin (4 ^ n),∑ c:Fin (4 ^ n),if c.val < b.val then f6b b c else 0):=by
     s1[← qn];a1 qj rfl;intro b _;a1 qj rfl;intro c _;by_cases h1':b.val < c.val
     . have h2':¬(c.val < b.val):=by o1
       simp[h1',h2']
     . by_cases h2':c.val < b.val
       . simp[h1',h2']
       . have ht:b.val=c.val:=by o1
         simp[f6b,ht]
   rw[bx,hn];ring
 rw[b2];unfold f0;rw[show ((ae n 1*aG n y*bo n y*bo n y).trace).re / (2*(2 ^ n:ℝ)) =
       (((ae n 1*aG n y*bo n y*bo n y).trace).re / (2 ^ n:ℝ)) / 2 by ring,
     eq,hm]
 ring
end TracePolysMatch
section CertGluing
def mw (ab:IdxTree Nat):List Nat->List (Nat × bA)
 | []=>[]
 | c :: cs =>
   let j:=c % 64;let v:=ab.get 0 (c / 128);let s:bA:=(((c / 64) % 2).beq 1,v);(j,s) :: mw ab cs
def lX:List Nat->List (Nat × bA)
 | []=>[]
 | c :: cs =>
   let j:=c % 64;let v:=c / 128;let s:bA:=(((c / 64) % 2).beq 1,v);(j,s) :: lX cs
def a5 (bound:Nat):List Nat->Bool
 | []=>true
 | a :: rest=>a.blt bound && a5 bound rest
lemma eH {ab:Nat} {l:List Nat} (h:a5 ab l=true) :
   ∀ a ∈ l,a < ab:=by
 induction l with
 | nil=>intro _ ha;cases ha
 | cons hd tl ih =>
   s1[a5,qr,Nat.blt_eq] at h;intro a ha;rcases List.mem_cons.mp ha with rfl | htl
   . x1 h.1
   . x1 ih h.2 a htl
def b4 (bound:Nat):IdxTree (List Nat)->Bool
 | .leaf l=>a5 bound l
 | .node l r=>b4 bound l && b4 bound r
lemma iZ {ab:Nat} {tr:IdxTree (List Nat)} (h:b4 ab tr=true) :
   ∀ k,∀ a ∈ tr.get [] k,a < ab:=by
 induction tr with
 | leaf l =>
   intro k a ha;s1[IdxTree.get] at ha;x1 eH h a ha
 | node l r ihl ihr =>
   s1[b4,qr] at h;intro k a ha;s1[IdxTree.get] at ha;split at ha
   . x1 ihl h.1 (k / 2) a ha
   . x1 ihr h.2 (k / 2) a ha
def aA (bound:Nat):List (List Nat × Bool)->Bool
 | []=>true
 | (m,_) :: rest=>a5 bound m && aA bound rest
lemma iI {ab:Nat} {l:List (List Nat × Bool)} (h:aA ab l=true) :
   ∀ p ∈ l,∀ a ∈ p.1,a < ab:=by
 induction l with
 | nil=>intro _ hp;cases hp
 | cons hd tl ih =>
   rcases hd with ⟨m,neg⟩;s1[aA,qr] at h;intro p hp a ha;rcases List.mem_cons.mp hp with rfl | htl
   . x1 eH h.1 a ha
   . x1 ih h.2 p htl a ha
lemma jb {ab:Nat} {l:List (List Nat × bA)}
  (h:(l.all fun p=>a5 ab p.1)=true) :
  ∀ p ∈ l,∀ a ∈ p.1,a < ab:=by
 intro p hp a ha;x1 eH (List.all_eq_true.mp h p hp) a ha
def aP (l:List bA) (k:Nat):ℝ :=
 match l[k]? with | some s=>a6 s | none=>0
def ix:List (List bA)->Nat->c6
 | [],_=>cN
 | l :: ls,k =>
   let v:bA:=match l[k]? with | some s=>s | none=>(false,0);fM (af v) (ix ls k)
lemma l3 (ab:List (List bA)) (k:Nat) :
   an (ix ab k)=∑ i:Fin ab.length,aP (ab[i.val]'i.isLt) k:=by
 induction ab with
 | nil=>simp[ix,dO]
 | cons hd tl ih =>
   s1[ix,eK,ck,ih,List.length_cons,Fin.sum_univ_succ];congr 1
   . cases h:hd[k]? <;> simp[aP,h,a6]
def bh (ab:List (List bA)) (ak:List bA):Nat->Nat->Bool
 | _,0=>true
 | k,cnt+1 =>
   let ax:bA:=match ak[k]? with | some s=>s | none=>(false,0);pC (ix ab k) (af ax) && bh ab ak (k+1) cnt
lemma a3 {ab:List (List bA)} {ak:List bA} {start cnt:Nat}
   (h:bh ab ak start cnt=true) :
   ∀ k,start<=k->k < start+cnt ->
     (∑ i:Fin ab.length,aP (ab[i.val]'i.isLt) k)=aP ak k:=by
 induction cnt generalizing start with
 | zero=>intro k h1 h2;omega
 | succ c ih =>
   s1[bh,qr] at h;intro k h1 h2;by_cases hk:k=start
   . subst hk
     have ax:=ln h.1;rw[l3,ck] at ax;rw[ax];cases ht:ak[k]? <;> simp[aP,ht,a6]
   . x1 ih h.2 k (by o1) (by o1)
lemma au {n nReps r:Nat} (h1:1 < 4 ^ n) (hnR:nReps<=64)
  {ab:Nat->Nat->Nat × Bool}
  (ak:∀ u a,u < 4 ^ n->a < 4 ^ n->ab u a=aM n u a)
  {f:(Fin (4 ^ n)->ℝ)->ℝ}
  (ax:∀ v:Fin (4 ^ n),ad n 1 v.val=false->∀ z,f (as (ba n v) z)=f z)
  {U Y:IdxTree (List (Nat × bA))} {V2 reps:IdxTree (List Nat)}
  (hV2:b4 (4 ^ n) V2=true)
  {az:ChunkTree (Nat × List Nat)} {exp:List bA}
  (a0:aJ nReps (aw ab n nReps r U Y V2 reps az) exp=true)
  (y:Fin (4 ^ n)->ℝ) :
  ((az.toList.map Prod.fst).map fun i =>
   ∑ j ∈ Finset.Ico i (i+(r - i)),
    (if i=j then (1:ℝ) else 2)*an (aj U Y i j) *
     ac n (fun z=>(aa n (V2.get [] i) z*aa n (V2.get [] j) z)*f z) y).sum =
   ∑ oid:Fin nReps,
    (match exp[oid.val]? with | some s=>a6 s | none=>0) *
     ac n (fun z=>aa n (reps.get [] oid.val) z*f z) y:=by
 rcases ie a0 with ⟨t,ht,hval⟩;rcases iE h1 hnR ak ax (iZ hV2) ht y with ⟨_,hsum⟩;rw[q4];change (az.toList.map fun p =>
  ∑ j ∈ Finset.Ico p.1 (p.1+(r - p.1)),
   (if p.1=j then (1:ℝ) else 2)*an (aj U Y p.1 j) *
    ac n (fun z=>(aa n (V2.get [] p.1) z*aa n (V2.get [] j) z)*f z) y).sum=_
 rw[hsum];unfold bS;a1 qj rfl;intro oid _;rw[hval oid.val oid.isLt]
lemma iY {n nReps:Nat} (h1:1 < 4 ^ n) (hnR:nReps<=64)
  {ak:Nat->Nat->Nat × Bool}
  (ax:∀ u a,u < 4 ^ n->a < 4 ^ n->ak u a=aM n u a)
  {reps:IdxTree (List Nat)}
  {az:ChunkTree (List Nat × c6 × List (List Nat × bA) × List Nat)} {exp:List bA}
  (ab:∀ it ∈ az.toList,(∀ a ∈ it.1,a < 4 ^ n)/\(∀ p ∈ it.2.2.1,∀ a ∈ p.1,a < 4 ^ n))
  (a0:aJ nReps (aZ ak n nReps reps az) exp=true)
  (y:Fin (4 ^ n)->ℝ) :
  (az.toList.map fun it =>
   an it.2.1*ac n (fun z=>aa n it.1 z*ag n it.2.2.1 z) y).sum =
   ∑ oid:Fin nReps,
    aP exp oid.val*ac n (aa n (reps.get [] oid.val)) y:=by
 rcases ie a0 with ⟨t,ht,hval⟩;rcases i9 h1 hnR ax ab ht y with ⟨_,hsum⟩;rw[hsum];unfold bS;a1 qj rfl;intro oid _;rw[hval oid.val oid.isLt];rfl
def a9 (n start cnt:Nat):List (List Nat × Bool) :=
 (List.range cnt).flatMap fun da =>
  let a:=start+da;(List.range (4 ^ n)).filterMap fun b =>
   let c:=a ^^^ b;if 1<=a/\a < b/\b < c/\ad n a b=false then
    some ([a,b,c],!(ah n a b % 4 == 0))
   else none
def aH (n start cnt:Nat):List (List Nat × Bool) :=
 (List.range cnt).flatMap fun db =>
  let b:=start+db;(List.range (4 ^ n)).filterMap fun c =>
   let a:=b ^^^ c ^^^ 1;if b < c/\ad n 1 b=true/\ad n 1 c=true/\ad n b c=false then
    some (cw [a,b,c],!((ah n a (b ^^^ c)+ah n b c) % 4 == 0))
   else none
lemma cE {α:Type} (a b:Nat) (f:Nat->List α) :
  ((List.range (a+b)).flatMap f) =
   ((List.range a).flatMap f) ++ ((List.range b).flatMap fun d=>f (a+d)):=by
 rw[List.range_add,List.flatMap_append,List.flatMap_map]
lemma gq {α:Type} (f:Nat->List α) :
  (List.range 64).flatMap f =
   ((List.range 8).flatMap fun d=>f (0+d)) ++
   ((List.range 8).flatMap fun d=>f (8+d)) ++
   ((List.range 8).flatMap fun d=>f (16+d)) ++
   ((List.range 8).flatMap fun d=>f (24+d)) ++
   ((List.range 8).flatMap fun d=>f (32+d)) ++
   ((List.range 8).flatMap fun d=>f (40+d)) ++
   ((List.range 8).flatMap fun d=>f (48+d)) ++
   ((List.range 8).flatMap fun d=>f (56+d)):=by
 have ab:=cE 56 8 f;have ak:=cE 48 8 f;have ax:=cE 40 8 f;have az:=cE 32 8 f;have a0:=cE 24 8 f;have a2:=cE 16 8 f;have h8:=cE 8 8 f;have h0:(List.range 8).flatMap f=(List.range 8).flatMap (fun d=>f (0+d)):=by
  s1[Nat.zero_add]
 rw[show (64:Nat)=56+8 from rfl,ab,
   show (56:Nat)=48+8 from rfl,ak,
   show (48:Nat)=40+8 from rfl,ax,
   show (40:Nat)=32+8 from rfl,az,
   show (32:Nat)=24+8 from rfl,a0,
   show (24:Nat)=16+8 from rfl,a2,
   show (16:Nat)=8+8 from rfl,h8,h0]
lemma dt :
  e6 3=a9 3 0 8 ++ a9 3 8 8 ++ a9 3 16 8 ++ a9 3 24 8 ++
   a9 3 32 8 ++ a9 3 40 8 ++ a9 3 48 8 ++ a9 3 56 8:=by
 unfold e6 a9;x1 gq _
lemma jk (ab:Nat) :
  aH 3 ab 8=aH 3 ab 4 ++ aH 3 (ab+4) 4:=by
 unfold aH;rw[show (8:Nat)=4+4 from rfl,cE];s1[Nat.add_assoc]
lemma cX :
  cQ 3=aH 3 0 8 ++ aH 3 8 8 ++ aH 3 16 8 ++ aH 3 24 8 ++
   aH 3 32 8 ++ aH 3 40 8 ++ aH 3 48 8 ++ aH 3 56 8:=by
 unfold cQ aH;x1 gq _
lemma bf {ab:Nat} {l1 l2:List (List Nat × Bool)}
   (h1:aA ab l1=true) (h2:aA ab l2=true) :
   aA ab (l1 ++ l2)=true:=by
 induction l1 with
 | nil=>x1 h2
 | cons hd tl ih =>
   rcases hd with ⟨m,neg⟩;s1[r3,aA,qr] at h1 ⊢;x1 ⟨h1.1,ih h1.2⟩
lemma bq {ab:Nat->Nat->Nat × Bool} {n:Nat} {ak:Bool}
   {m0:List Nat} {ax:Bool} {p1 p2:List (List Nat × Bool)} {w1 w2:List Nat}
   (h1:aI ab n ak m0 ax p1 w1=true)
   (h2:aI ab n ak m0 ax p2 w2=true) :
   aI ab n ak m0 ax (p1 ++ p2) (w1 ++ w2)=true:=by
 induction p1 generalizing w1 with
 | nil =>
   cases w1 with
   | nil=>x1 h2
   | cons _ _=>simp[aI] at h1
 | cons hd tl ih =>
   rcases hd with ⟨m,neg⟩;cases w1 with
   | nil=>simp[aI] at h1
   | cons w ws =>
     s1[r3,aI] at h1 ⊢;cases hw:cb ab n ak 9 w m with
     | none=>rw[hw] at h1;simp at h1
     | some res =>
       rcases res with ⟨m',fl⟩;rw[hw] at h1;dsimp only at h1 ⊢;s1[qr] at h1 ⊢;x1 ⟨h1.1,ih h1.2⟩
def dk (r:Nat) (U Y:IdxTree (List (Nat × bA)))
  (polyLists:IdxTree (List (List Nat × Bool))) (m0s:IdxTree (List Nat)) (lens:IdxTree Nat) :
  List (List Nat × c6 × List (List Nat × bA) × List Nat) :=
 (List.range r).flatMap fun i =>
  let pi:=al (polyLists.get [] i);(List.range (r - i)).map fun d =>
   let j:=i+d;let ab:=lens.get 0 j;let ak:=if i.beq j then ab else 2*ab
   let c:=am ak (aj U Y i j);(m0s.get [] j,c,pi,[])
lemma e0 {n r:Nat} (h1:1 < 4 ^ n)
   {b0:Nat->Nat->Nat × Bool}
   (b1:∀ u a,u < 4 ^ n->a < 4 ^ n->b0 u a=aM n u a)
   {stabOnly:Bool}
   {U Y:IdxTree (List (Nat × bA))}
   {polyLists:IdxTree (List (List Nat × Bool))} {m0s:IdxTree (List Nat)}
   {lens:IdxTree Nat} {cWits:IdxTree (List Nat)}
   {P:Fin r->(Fin (4 ^ n)->ℝ)->ℝ}
   (bk:∀ i:Fin r,∀ z,P i z=aL n (polyLists.get [] i.val) z)
   (a0:∀ i:Fin r,∀ v:Fin (4 ^ n),(stabOnly=true->ad n 1 v.val=false) ->
     ∀ z,P i (as (ba n v) z)=P i z)
   (bm:∀ i:Fin r,aA (4 ^ n) (polyLists.get [] i.val)=true)
   (br:∀ i:Fin r,(polyLists.get [] i.val).length=lens.get 0 i.val)
   (bs:∀ i:Fin r,aI b0 n stabOnly (m0s.get [] i.val) false (polyLists.get [] i.val) (cWits.get [] i.val)=true)
   (y:Fin (4 ^ n)->ℝ) :
   ac n (fun z =>
     ∑ i:Fin r,∑ j:Fin r,
       if i.val<=j.val then
         (if i=j then (1:ℝ) else 2)*an (aj U Y i.val j.val)*(P i z*P j z)
       else 0) y =
   ((dk r U Y polyLists m0s lens).map fun it =>
     an it.2.1*ac n (fun z=>aa n it.1 z*ag n it.2.2.1 z) y).sum:=by
 have a2:∀ i j:Fin r,
     ac n (fun z=>P i z*P j z) y =
       ((lens.get 0 j.val:Nat):ℝ) *
         ac n (fun z=>aa n (m0s.get [] j.val) z*ag n (al (polyLists.get [] i.val)) z) y:=by
   intro i j;have h1':(fun z=>P i z*P j z)=fun z=>aL n (polyLists.get [] j.val) z*P i z:=by
     funext z;rw[bk j z];ring
   rw[h1',jR h1 b1 (a0 i) (iI (bm j)) (bs j) y,br j];s1[qm,↓reduceIte];congr 1;have h2':(fun z=>aa n (m0s.get [] j.val) z*P i z) =
       fun z=>aa n (m0s.get [] j.val) z*ag n (al (polyLists.get [] i.val)) z:=by
     funext z;rw[bk i z,ia]
   rw[h2']
 rw[fN];have bx:∀ i:Fin r,
     ac n (fun z=>∑ j:Fin r,
       if i.val<=j.val then
         (if i=j then (1:ℝ) else 2)*an (aj U Y i.val j.val)*(P i z*P j z)
       else 0) y =
     ((List.range (r - i.val)).map fun d =>
       let j:=i.val+d;let ab:=if i.val.beq j then lens.get 0 j else 2*lens.get 0 j
       an (am ab (aj U Y i.val j)) *
         ac n (fun z=>aa n (m0s.get [] j) z*ag n (al (polyLists.get [] i.val)) z) y).sum:=by
   intro i;rw[fN];have az:∀ j:Fin r,
       ac n (fun z=>if i.val<=j.val then
         (if i=j then (1:ℝ) else 2)*an (aj U Y i.val j.val)*(P i z*P j z)
       else 0) y =
       if i.val<=j.val then
         let ab:=if i.val.beq j.val then lens.get 0 j.val else 2*lens.get 0 j.val
         an (am ab (aj U Y i.val j.val)) *
           ac n (fun z=>aa n (m0s.get [] j.val) z*ag n (al (polyLists.get [] i.val)) z) y
       else 0:=by
     intro j;by_cases hle:i.val<=j.val
     . s1[sk hle]
       rw[eB,a2 i j];by_cases hij:i=j
       . subst hij
         s1[↓reduceIte,Nat.beq_refl,eP];ring
       . have ca:i.val.beq j.val=false:=by
           cases hb:i.val.beq j.val
           . rfl
           . exfalso;x1 hij (Fin.ext (Nat.beq_eq.mp hb))
         s1[hij,↓reduceIte,ca,qm,eP,Nat.cast_mul,qS];ring
     . s1[sl hle];x1 gO n 0 y
   simp_rw [az];let G (j:Nat):ℝ :=
     let ab:=if i.val.beq j then lens.get 0 j else 2*lens.get 0 j
     an (am ab (aj U Y i.val j)) *
       ac n (fun z=>aa n (m0s.get [] j) z*ag n (al (polyLists.get [] i.val)) z) y
   have bc:(∑ j:Fin r,if i.val<=j.val then G j.val else 0) =
       ∑ j ∈ Finset.range r,if i.val<=j then G j else 0 :=
     qD (fun j=>if i.val<=j then G j else 0) r
   rw[bc,← rF];have bi:(Finset.range r).filter (fun j=>i.val<=j)=(Finset.range (r - i.val)).image (fun d=>i.val+d):=by
     ext j;s1[q8,Finset.mem_range,Finset.mem_image];constructor
     . intro ⟨hj,hle⟩;x1 ⟨j - i.val,by o1,by o1⟩
     . rintro ⟨d,hd,rfl⟩;x1 ⟨by o1,by o1⟩
   rw[bi,Finset.sum_image (fun a _ b _ h=>by o1)]
   rw[← qU _ qX];congr 1;ext x;simp
 simp_rw [bx];unfold dk;rw[List.map_flatMap];have ak:∀ (l:List Nat) (g:Nat->List ℝ),(l.flatMap g).sum=(l.map fun i=>(g i).sum).sum:=by
   intro l g;induction l with | nil=>rfl | cons a tl ih=>simp[List.flatMap_cons,List.sum_append,ih]
 rw[ak];have h1':(∑ i:Fin r,((List.range (r - i.val)).map fun d =>
       let j:=i.val+d;let ab:=if i.val.beq j then lens.get 0 j else 2*lens.get 0 j
       an (am ab (aj U Y i.val j)) *
         ac n (fun z=>aa n (m0s.get [] j) z*ag n (al (polyLists.get [] i.val)) z) y).sum) =
     ∑ i ∈ Finset.range r,((List.range (r - i)).map fun d =>
       let j:=i+d;let ab:=if i.beq j then lens.get 0 j else 2*lens.get 0 j
       an (am ab (aj U Y i j)) *
         ac n (fun z=>aa n (m0s.get [] j) z*ag n (al (polyLists.get [] i)) z) y).sum :=
   qD (fun i=>((List.range (r - i)).map fun d =>
     let j:=i+d;let ab:=if i.beq j then lens.get 0 j else 2*lens.get 0 j
     an (am ab (aj U Y i j)) *
       ac n (fun z=>aa n (m0s.get [] j) z*ag n (al (polyLists.get [] i)) z) y).sum) r
 rw[h1',← qU _ qX];have bz:(List.range r).toFinset=Finset.range r:=by ext x;simp
 rw[bz];congr 1;funext i;dsimp only;rw[q4];rfl
lemma cO (n:Nat) (m0:List Nat) (l1 l2:List (List Nat × Bool))
  (y:Fin (4 ^ n)->ℝ) :
  ac n (fun z=>aa n m0 z*ag n (al (l1 ++ l2)) z) y =
   ac n (fun z=>aa n m0 z*ag n (al l1) z) y +
   ac n (fun z=>aa n m0 z*ag n (al l2) z) y:=by
 have ab:(fun z=>aa n m0 z*ag n (al (l1 ++ l2)) z) =
   fun z=>aa n m0 z*ag n (al l1) z +
    aa n m0 z*ag n (al l2) z:=by
  funext z;s1[al,rb,e4];ring
 rw[ab,fO]
def eS (ab:List bA):Nat->Nat->Bool
 | _,0=>true
 | k,cnt+1 =>
   let ok:=match ab[k]? with | some (_,0)=>true | none=>true | _=>false;ok && eS ab (k+1) cnt
def fV (nReps target_c lcm n:Nat) (ab:List bA):Bool :=
 let ak:=match ab[0]? with | some (false,v)=>v.beq (target_c*lcm) | _=>false;let ax:=match ab[1]? with | some (true,v)=>v.beq ((4 ^ n - 1)*lcm) | _=>false;ak && ax && eS ab 2 (nReps - 2)
lemma gc {nReps target_c lcm n:Nat} (h1:1 < 4 ^ n) (hnR:2<=nReps)
   {reps:IdxTree (List Nat)} (bi:reps.get [] 0=[]) (bk:reps.get [] 1=[1,1])
   {a0:List bA} (bm:fV nReps target_c lcm n a0=true)
   (y:Fin (4 ^ n)->ℝ) :
   (∑ oid:Fin nReps,aP a0 oid.val*ac n (aa n (reps.get [] oid.val)) y) =
     ((target_c*lcm:Nat):ℝ) -
       (((4 ^ n - 1)*lcm:Nat):ℝ)*ac n (fun z=>(z ⟨1,h1⟩) ^ 2) y:=by
 unfold fV at bm;s1[qr] at bm;rcases bm with ⟨⟨hok0,hok1⟩,hzeros⟩;have ak:∀ bc b2,eS a0 bc b2=true ->
     ∀ k,bc<=k->k < bc+b2->aP a0 k=0:=by
   intro bc b2;induction b2 generalizing bc with
   | zero=>intro _ k h1' h2';omega
   | succ c ih =>
     intro h k h1' h2';s1[eS,qr] at h;by_cases hk:k=bc
     . subst hk
       cases ht:a0[k]? with
       | none=>simp[aP,ht]
       | some s =>
         rcases s with ⟨neg,mag⟩;cases mag with
         | zero=>cases neg <;> simp[aP,ht,a6]
         | succ _=>simp[ht] at h
     . x1 ih (bc+1) h.2 k (by o1) (by o1)
 have br:aP a0 0=((target_c*lcm:Nat):ℝ):=by
   cases ht:a0[0]? with
   | none=>simp[ht] at hok0
   | some s =>
     rcases s with ⟨neg,v⟩;cases neg with
     | false =>
       s1[ht,Nat.beq_eq] at hok0;simp[aP,ht,a6,hok0]
     | true=>simp[ht] at hok0
 have bs:aP a0 1=-(((4 ^ n - 1)*lcm:Nat):ℝ):=by
   cases ht:a0[1]? with
   | none=>simp[ht] at hok1
   | some s =>
     rcases s with ⟨neg,v⟩;cases neg with
     | false=>simp[ht] at hok1
     | true =>
       s1[ht,Nat.beq_eq] at hok1;simp[aP,ht,a6,hok1]
 have bx:∀ oid:Fin nReps,oid.val ≠ 0->oid.val ≠ 1->aP a0 oid.val=0:=fun oid h0 h1' =>
   ak 2 (nReps - 2) hzeros oid.val (by o1) (by o1)
 let o0:Fin nReps:=⟨0,by o1⟩;let o1:Fin nReps:=⟨1,by o1⟩;rw[← qs _ _ (qk o0)];have ab:o1 ∈ Finset.univ.erase o0:=Finset.mem_erase.mpr ⟨by intro h;have:=sm Fin.val h;simp[o0,o1] at this,qk _⟩;rw[← qs _ _ ab];have a2:∑ oid ∈ (Finset.univ.erase o0).erase o1,
     aP a0 oid.val*ac n (aa n (reps.get [] oid.val)) y=0:=by
   a1 qE;intro oid hoid
   have h1':oid ≠ o1:=(Finset.mem_erase.mp hoid).1;have h0':oid ≠ o0:=(Finset.mem_erase.mp (Finset.mem_erase.mp hoid).2).1;rw[bx oid (fun h=>h0' (Fin.ext h)) (fun h=>h1' (Fin.ext h)),sp]
 rw[a2,sr];dsimp only [o0,o1];rw[br,bs,bi,bk];have b0:ac n (aa n []) y=1:=by
   have az:aa n []=fun _=>(1:ℝ):=by funext z;rfl
   rw[az,gO]
 have b1:ac n (aa n [1,1]) y=ac n (fun z=>(z ⟨1,h1⟩) ^ 2) y:=by
   have az:aa n [1,1]=fun z=>(z ⟨1,h1⟩) ^ 2:=by
     funext z;s1[aa,h1,↓reduceDIte,su,sq]
   rw[az]
 rw[b0,b1];ring
def dN (s:String):List Nat :=
 let rec go:List UInt8->Nat->List Nat
   | [],_=>[]
   | b :: bs,acc =>
     let v:=b.toNat;if v.beq 126 then acc :: go bs 0
     else go bs (acc*90+(if v.ble 91 then v - 35 else v - 36))
 go s.toByteArray.data.toList 0
def aN:List String->List Nat
 | []=>[]
 | s :: ss=>dN s ++ aN ss
def dR (s:String):List (Nat × bA) :=
 (dN s).map fun x=>(x &&& 127,(((x >>> 7) &&& 1).beq 1,x >>> 8))
def qi:List String->List (Nat × bA)
 | []=>[]
 | s :: ss=>dR s ++ qi ss
def dS (s:String):List bA :=
 (dN s).map fun x=>((x &&& 1).beq 1,x >>> 1)
def fU:List String->List bA
 | []=>[]
 | s :: ss=>dS s ++ fU ss
def qd {α:Type}:List α->List α
 | []=>[]
 | [a]=>[a]
 | a :: _ :: xs=>a :: qd xs
def qh {α:Type}:List α->List α
 | []=>[]
 | [_]=>[]
 | _ :: b :: xs=>b :: qh xs
def cL {α:Type} (defv:α):Nat->List α->IdxTree α
 | 0,xs=>IdxTree.leaf (xs.headD defv)
 | d+1,xs=>IdxTree.node (cL defv d (qd xs)) (cL defv d (qh xs))
def gb (d:Nat) (ab:List (List Nat)):IdxTree (List (Nat × bA)) :=
 cL [] d (ab.map lX)
def lJ (vs:IdxTree Nat) (d:Nat) (ab:List (List Nat)):IdxTree (List (Nat × bA)) :=
 cL [] d (ab.map (mw vs))
def bv {α:Type}:List α->ChunkTree α
 | xs =>
   let rec go:Nat->List α->ChunkTree α
     | 0,ys=>ChunkTree.leaf ys
     | d+1,ys =>
       let m:=ys.length / 2;if m.ble 2 then ChunkTree.leaf ys
       else ChunkTree.br (go d (ys.take m)) (go d (ys.drop m))
   go 5 xs
abbrev qe:=List Nat × c6 × List (List Nat × bA) × List Nat
lemma ci {n nReps:Nat} (h1:1 < 4 ^ n) (hnR:nReps<=64)
  {ak:Nat->Nat->Nat × Bool}
  (ax:∀ u a,u < 4 ^ n->a < 4 ^ n->ak u a=aM n u a)
  {reps:IdxTree (List Nat)} {az:ChunkTree qe} {exp:List bA}
  (hbd:(az.toList.all fun it=>a5 (4 ^ n) it.1 && it.2.2.1.all fun p=>a5 (4 ^ n) p.1)=true)
  (hok:aJ nReps (aZ ak n nReps reps az) exp=true)
  (y:Fin (4 ^ n)->ℝ) :
  (az.toList.map fun it=>an it.2.1*ac n (fun z=>aa n it.1 z*ag n it.2.2.1 z) y).sum =
   ∑ oid:Fin nReps,aP exp oid.val*ac n (aa n (reps.get [] oid.val)) y:=by
 e1 iY h1 hnR ax ?_ hok y
 intro it a0;have ab:=List.all_eq_true.mp hbd it a0;s1[qr] at ab;x1 ⟨eH ab.1,jb ab.2⟩
end CertGluing
abbrev L:=@IdxTree.leaf
abbrev N:=@IdxTree.node
abbrev C:=@ChunkTree.leaf
abbrev B:=@ChunkTree.br
abbrev P (k:Nat):bA:=(false,k)
abbrev M (k:Nat):bA:=(true,k)
def bj:=cL [] 6 [[],[1],[1,1],[1,1,1],[1,1,1,1],[1,1,2,2],[1,1,2,3],[1,1,4,4],[1,2,2],[1,2,3],[1,2,4,6],[1,2,12,15],[1,4,4],[2,2],[2,2,2,2],[2,2,2,3],[2,2,3,3],[2,2,4,4],[2,2,8,8],[2,2,8,9],[2,2,12,12],[2,3],[2,3,4,4],[2,3,8,9],[2,4,6],[2,6,8,12],[2,12,15],[4,4],[4,4,4,4],[4,4,5,5],[4,4,6,6],[4,4,7,7],[4,5,6,7]]
def c5:=cL [] 5 [[],[1,1],[1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,2,2],[1,1,1,1,4,4],[1,1,1,2,3],[1,1,1,2,12,15],[1,1,2,2],[1,1,2,2,3,3],[1,1,2,2,4,4],[1,1,2,2,12,12],[1,1,2,3,8,9],[1,1,2,4,6],[1,1,2,6,8,12],[1,1,4,4],[1,1,4,4,5,5],[1,1,4,4,7,7],[1,1,4,5,6,7],[1,2,3],[1,2,4,6,8,9],[1,2,12,15]]
def c9:=cL [] 5 [[],[1],[1,1],[2,2],[3,3],[4,4],[5,5],[6,6],[7,7],[8,8],[9,9],[10,10],[11,11],[12,12],[13,13],[14,14],[15,15],[2,3],[4,5],[6,7],[8,9],[10,11],[12,13],[14,15]]
lemma l0:b4 (4 ^ 2) c9=true:=by d1
def gf:=cL [] 4 [[2],[3],[1,2],[1,3],[4,6],[4,7],[5,6],[5,7],[8,10],[8,11],[9,10],[9,11],[12,14],[12,15],[13,14],[13,15]]
lemma py:b4 (4 ^ 2) gf=true:=by d1
def gg:=cL [] 4 [[4],[5],[1,4],[1,5],[2,6],[2,7],[3,6],[3,7],[8,12],[8,13],[9,12],[9,13],[10,14],[10,15],[11,14],[11,15]]
lemma pz:b4 (4 ^ 2) gg=true:=by d1
def lk:=cL 0 4 (dN ")/~+.~/V~4j~=G~?3~A?~lx~q;~$,5~")
def bd:=lJ lk 2 [dN "/l~.F~%r~,<~",[897,130,707],[514,3],[387]]
def bg:=gb 3 [[192,834,451],[257,322,195],[128],[129],[130],[131]]
def nc:=gb 2 [[27776],[21888,9217],dN "Jn~4k~$`j~",dN "$)#~L{~_h~Jq~"]
lemma lC:bU 4 bg 0 6=true:=by d1
lemma lB:aD 4 bd nc 65536 12288 0 4=true:=by d1
lemma lV:∀ x:Fin 4->ℝ,0<=∑ a:Fin 4,∑ b:Fin 4,x a*a6 (eC bd a.val b.val)*x b :=
 bZ (S:=256) (lcm:=12288) (by d1) (fun i=>by
  x1 ar lB i.val (qt _) i.isLt)
def n5:=cL 0 5 (aN ["'~P~%/~'b~(A~*M~+S~-{~2O~5U~:5~Cl~KS~LY~W;~d#~kM~$8l~$Vj~","%f^~')x~)vt~.v?~"])
def f6:=lJ n5 4 [dN "B=~@s~;v~,}~-#~;y~;z~;{~-'~-(~-)~>0~>1~>2~",dN "?L~9)~*0~*1~9,~9-~9.~*5~*6~*7~<e~<f~<g~",dN "4+~%2~%3~.J~.K~.L~%7~%8~%9~3N~2)~2*~",dN "/o~+W~%4~%5~%6~+[~(k~+^~%{~%|~%}~",dN "/p~%4~%5~%6~(j~+]~(l~%{~%|~%}~",dN "4.~.K~.L~%7~%8~%9~2(~3O~2*~",dN "4/~*~%7~%8~%9~2(~2)~3P~",dN "40~%7~%8~%9~2(~2)~3P~",dN "/t~+]~(l~%{~%|~%}~",dN "/u~(+~%{~%|~%}~",dN "/v~%{~%|~%}~",dN "9s~7'~7(~",[2060,1805],[2061],[1678]]
def gL:=gb 5 [[128,193,198,199,329,330,205],[128],[129],[194,134,135,203,141],[130],[195,137,138],[131],[196,137,138],[132],[197,134,135,204,141],[133],[134],[135],[200,137,138],[136],[137],[138],[139],[206],[142],[140],[141],[142],[142]]
def pU:=gb 4 [[734336],dN "Wc-~(J:~",dN ",M[~$GX~1V?~",dN "wv~$R{~4+~.N}~",dN "wv~$R{~4+~(Hq~-.b~",dN ",M[~$GX~$s;~5R~.I~1J{~",dN ",M[~$GX~$s;~5R~.I~$]{~1BK~",dN ",M[~$GX~$s;~5R~.I~$]{~)lA~/]q~",dN "wv~$R{~4+~(Hq~n#~*2~*3~.L~-*M~",dN "wv~$R{~4+~&;J~'FI~*2~*3~.L~''3~,9,~",dN "wv~$R{~4+~(Hq~n#~*2~*3~.L~hC~)tu~*A%~",dN "7rh~%=y~&P'~,}~(f~%%,~$l5~&$e~%7~%9~+L$~",dN "7rh~%=y~$Un~$L~$M~&fH~$l5~&$e~%7~%9~'^{~*(r~",dN "7rh~%=y~$Un~$L~$M~$Dk~&v)~)TX~-'~(k~5Y~$8i~%<^~(W4~",[143118]]
lemma oZ:bU 15 gL 0 24=true:=by d1
lemma oY:aD 15 f6 pU 4194304 12288 0 15=true:=by d1
lemma px:∀ x:Fin 15->ℝ,0<=∑ a:Fin 15,∑ b:Fin 15,x a*a6 (eC f6 a.val b.val)*x b :=
 bZ (S:=2048) (lcm:=12288) (by d1) (fun i=>by
  x1 ar oY i.val (qt _) i.isLt)
def n0:=cL 0 4 (dN "$)~%/~&5~)G~+S~0r~S#~$.A~$7x~(mf~(s)~")
def f4:=lJ n0 4 [dN "+S~-a~.G~(f~)P~(l~",dN "18~0S~$M~%8~$S~",dN "19~$M~%8~$S~",[259],[644,457,394],[261],[262],[263],[264],[649,10],[650],[267]]
def gJ:=gb 4 [[192,129,130,201,138],[128],[129],[130],[196,201,138],[195],[131],[132],[133],[134],[135],[136],[139],[137],[138],[139]]
def pS:=gb 4 [[38272],[83392,98177],dN ".;'~.0F~$?)~",[7299],dN "r7~m{~>'~%,5~",[7301],[7302],[7303],[7304],dN "rx~na~>h~gY~$zL~",dN "r7~m{~>'~ft~$?0~$Kz~",[7307]]
lemma oV:bU 12 gJ 0 16=true:=by d1
lemma oU:aD 12 f4 pS 262144 12288 0 12=true:=by d1
lemma pt:∀ x:Fin 12->ℝ,0<=∑ a:Fin 12,∑ b:Fin 12,x a*a6 (eC f4 a.val b.val)*x b :=
 bZ (S:=512) (lcm:=12288) (by d1) (fun i=>by
  x1 ar oU i.val (qt _) i.isLt)
def n3:=cL 0 3 (dN "';~*M~-`~/l~3#~5/~65~>f~")
def f5:=lJ n3 4 [dN ",z~*p~*r~$O~*v~",dN ",{~*q~*s~$P~*w~",[770,388,70,392],[771,389,71,393],[772,70,392],[773,71,393],[518,328],[519,329],[776],[777]]
def gK:=gb 4 [[128,134,136],[129,135,137],[128],[129],[194,134,136],[195,135,137],[130],[131],[196,134,136],[197,135,137],[132],[133],[134],[135],[136],[137]]
def pT:=gb 4 [[3584],[3585],[2496,1538],[2497,1539],dN ">f~$K~4-~",dN ">g~$L~4.~",dN ".E~%r~%t~>+~",dN ".F~%s~%u~>,~",dN ">f~$K~0W~.M~",dN ">g~$L~0X~.N~"]
lemma oX:bU 10 gK 0 16=true:=by d1
lemma oW:aD 10 f5 pT 4096 12288 0 10=true:=by d1
lemma pv:∀ x:Fin 10->ℝ,0<=∑ a:Fin 10,∑ b:Fin 10,x a*a6 (eC f5 a.val b.val)*x b :=
 bZ (S:=64) (lcm:=12288) (by d1) (fun i=>by
  x1 ar oW i.val (qt _) i.isLt)
def nW:=cL 0 4 (dN "&5~';~*M~_f~%nx~%s5~%uA~&Br~-[l~")
def f3:=lJ nW 4 [[512,777,780,781],dN ".F~$K~($~(%~$N~$O~((~()~",[2],[259,132,135,136],[260,135,136],[5],[6],[263,136],[264],[905,652,653],[10],[11],[908,653],[909],[14],[15]]
def gI:=gb 5 [[194,195,196,197,198,199,200],[128],[129],[130],[130],[131],[131],[132],[132],[133],[133],[134],[134],[135],[135],[136],[136],[137],[138],[139],[140],[141],[142],[143]]
def pR:=gb 4 [[89344],[173313],[769,7426],dN "$BZ~/n~$&u~",dN "$BZ~/n~6y~$%O~",dN "+T~%1~.H~+W~vT~",dN "+T~%1~.H~+W~&Z~vU~",dN "$BZ~/n~6y~2b~+X~+Y~}a~",dN "$BZ~/n~6y~2b~+X~+Y~/s~}b~",[92032,31241],[7562],[7563],dN ".CW~$;X~&^`~",dN ".CW~$;X~$j/~&4J~",[7566],[7567]]
lemma oO:bU 16 gI 0 24=true:=by d1
lemma oN:aD 16 f3 pR 262144 12288 0 16=true:=by d1
lemma pr:∀ x:Fin 16->ℝ,0<=∑ a:Fin 16,∑ b:Fin 16,x a*a6 (eC f3 a.val b.val)*x b :=
 bZ (S:=512) (lcm:=12288) (by d1) (fun i=>by
  x1 ar oN i.val (qt _) i.isLt)
def hX:=bv [(0,dN "$~&~(~>~-=2~Z~%&~$(u~'s~1R~2y~.a~0,~$1J~0H~$4<~3:~N~1c~.q~"),(1,dN "(~*~4~-=(~<~$c~$(V~'T~1H~2o~.V~/}~$1,~0*~$3y~2w~6~1J~.X~"),(2,dN ",~.~-<}~2~$X~$(L~'J~1B~2i~.P~/w~$0}~/{~$3o~2m~0~1D~.R~"),(3,dN "@~D~F~$m~$(a~'_~H~%)e~&:~'a~L~$s~&>~$'@~B~J~&<~"),(4,aN ["-=4~RW;4~$Tg2~-=@~o$g~$'@QX~-=<~$Tg.~%;MT~S=}T~%;MR~o$a~-=:~","-=6~$'@QZ~$Tg0~"]),(5,dN "]~_~a~c~1Z~fwV~.i~$1<~1u~1w~/(~/*~P~1e~.s~"),(6,dN "%(~%.~%,~$2]~%50~$/k~0:~-/B~-/@~+->~+-<~$w~-/0~+-,~"),(7,dN "$(w~$(y~1a~gxR~%0s~gua~*5A6~*5A4~(hsD~(hsB~$(k~(hs2~*5A$~"),(8,dN "'u~$2c~&6,~fs>~&3:~-22~-24~+0.~+00~'i~+/y~-1}~"),(9,dN "1T~1X~%3a~&4c~gw,~&4a~%3e~fv0~1_~1V~%3c~"),(10,dN "2{~%5,~&6.~3,~$4.~$4(~3&~$M_}~2}~%5.~"),(11,dN ".c~.g~.o~$/q~gt:~&1o~%0q~.m~.e~"),(12,dN "0.~$16~04~%2>~fte~&3>~08~00~"),(13,dN "$1L~$1N~(h{u~(h{s~(h{c~*5IT~$1@~"),(14,dN "0J~+8_~+8a~+8N~-:R~0>~"),(15,dN "$4>~$4@~*5LF~$42~(i#T~"),(16,dN "3<~-=D~30~+;@~"),(17,[33,47,303]),(18,dN "_~e~1y~/,~"),(19,dN "$(y~*5A9~(hsG~"),(20,[1313,17711]),(21,[1057]),(22,[9403,4203714]),(23,[9659])]
def eA:=fU [")Gd~4#'~D:r~>aU~+0r~4)$~5uA~%^x~@m6~Csf~~~&tx~1<s~(GG~+g6~","'iA~S$~+:M~/DZ~S$~/(Y~%;l~){5~~~~,$g~&=t~%qj~'TY~%p#~.+H~"]
lemma nm:aJ 33 (aw hZ 2 33 24 gL f6 c9 bj hX) eA=true:=by d1
def is:=fU [")Gd~4#'~D:r~>aU~+0r~4)$~5uA~%^x~@m6~Csf~~~&tx~1<s~(GG~+g6~","'iA~S$~+:M~/DZ~S$~/(Y~%;l~){5~~~~,$g~&=t~%qj~'TY~%p#~.+H~"]
lemma nl:bh [eA] is 0 33=true:=by d1
lemma n4:([(hX.toList.map Prod.fst)]).flatten=List.range 24:=by rfl
lemma pw (y:Fin (4 ^ 2)->ℝ) :
  ac 2 (fun z=>(∑ i:Fin 24,∑ j:Fin 24,
   if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj gL f6 i.val j.val) *
    (aa 2 (c9.get [] i.val) z*aa 2 (c9.get [] j.val) z) else 0)*bK 1 (3:ℝ) z) y =
  ∑ oid:Fin 33,aP is oid.val*ac 2 (fun z=>aa 2 (bj.get [] oid.val) z*bK 1 (3:ℝ) z) y:=by
 have h1:=bl (U:=gL) (Y:=f6) (V2:=c9) (reps:=bj)
  (f:=bK 1 (3:ℝ)) (rowIdxLists:=[(hX.toList.map Prod.fst)]) (expChunks:=[eA])
  n4 rfl (fun k hk z=>by
   s1[List.length_cons,List.length_nil] at hk;have ab:k=0:=by o1
   subst ab;x1 au (n:=2) (nReps:=33) (r:=24) (by d1) (by d1) gh (fun v hv z=>a8 (m:=1) (3:ℝ) v hv z) l0 nm z)
  y
 rw[h1];a1 qj rfl;intro oid _;have ak:=a3 nl oid.val (qt _) oid.isLt;change (∑ k:Fin ([eA]).length,aP ([eA][k.val]'k.isLt) oid.val)*_ = _;rw[ak]
def hT:=bv [(0,dN ">~N~4~6~T~${~X~%%~"),(1,dN "-=2~6~-=(~RW;A~$Tg?~S=}d~%;Ma~"),(2,dN ".~0~8~$_~:~$b~"),(3,dN "-<}~RW;#~$Tf|~S=}G~%;MD~"),(4,dN "a~e~17~.E~"),(5,[63,65]),(6,[191]),(7,dN "%,~.E~17~"),(8,[17701]),(9,[25893]),(10,[17829]),(11,[26021]),(12,dN "(h{u~(h{x~"),(13,dN "(h{s~(h{x~"),(14,[66749]),(15,[66751])]
def ey:=fU ["~~~~~:Q;~:;y~~,qM~,#a~E/~E0~~%/#~~~~~<Y~~~yB~~~$QS~~$QT~~~~","$7x~<Y~E0~"]
lemma ni:aJ 33 (aw hZ 2 33 16 gJ f4 gf bj hT) ey=true:=by d1
def iq:=fU ["~~~~~:Q;~:;y~~,qM~,#a~E/~E0~~%/#~~~~~<Y~~~yB~~~$QS~~$QT~~~~","$7x~<Y~E0~"]
lemma nh:bh [ey] iq 0 33=true:=by d1
lemma nZ:([(hT.toList.map Prod.fst)]).flatten=List.range 16:=by rfl
lemma ps (y:Fin (4 ^ 2)->ℝ) :
  ac 2 (fun z=>(∑ i:Fin 16,∑ j:Fin 16,
   if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj gJ f4 i.val j.val) *
    (aa 2 (gf.get [] i.val) z*aa 2 (gf.get [] j.val) z) else 0)*bK 1 (3:ℝ) z) y =
  ∑ oid:Fin 33,aP iq oid.val*ac 2 (fun z=>aa 2 (bj.get [] oid.val) z*bK 1 (3:ℝ) z) y:=by
 have h1:=bl (U:=gJ) (Y:=f4) (V2:=gf) (reps:=bj)
  (f:=bK 1 (3:ℝ)) (rowIdxLists:=[(hT.toList.map Prod.fst)]) (expChunks:=[ey])
  nZ rfl (fun k hk z=>by
   s1[List.length_cons,List.length_nil] at hk;have ab:k=0:=by o1
   subst ab;x1 au (n:=2) (nReps:=33) (r:=16) (by d1) (by d1) gh (fun v hv z=>a8 (m:=1) (3:ℝ) v hv z) py ni z)
  y
 rw[h1];a1 qj rfl;intro oid _;have ak:=a3 nh oid.val (qt _) oid.isLt;change (∑ k:Fin ([ey]).length,aP ([ey][k.val]'k.isLt) oid.val)*_ = _;rw[ak]
def hW:=bv [(0,dN "Z~<~T~RW;A~1i~fwd~.w~$1I~"),(1,dN "%&~$c~${~$Tg?~$2k~%5=~$/y~0G~"),(2,dN "2~8~RW;#~1L~fwE~.Z~$1+~"),(3,dN "$X~$_~$Tf|~$2N~%4z~$/]~0)~"),(4,dN "$(a~$(k~V~2^~&H~/l~"),(5,dN "'_~'i~$}~2^~$'J~/l~"),(6,dN "-=@~2^~-=K~/l~%;Md~"),(7,dN "o$g~2^~o$r~/l~S=}f~"),(8,dN "gw,~*5IT~%3o~';~"),(9,dN "&4a~-:R~fv:~';~"),(10,dN "3,~';~&6=~"),(11,dN "$4.~';~gxd~"),(12,dN "gt:~(i#T~"),(13,[25635,66989]),(14,[17577]),(15,[541865])]
def ez:=fU ["~~~~~~~$7x~~~$}5~'o5~$QS~~~~~%/#~~~%UG~~%p$~~&H5~pm~%UG~u)~~","~~~~"]
lemma nk:aJ 33 (aw hZ 2 33 16 gK f5 gg bj hW) ez=true:=by d1
def ir:=fU ["~~~~~~~$7x~~~$}5~'o5~$QS~~~~~%/#~~~%UG~~%p$~~&H5~pm~%UG~u)~~","~~~~"]
lemma nj:bh [ez] ir 0 33=true:=by d1
lemma n2:([(hW.toList.map Prod.fst)]).flatten=List.range 16:=by rfl
lemma pu (y:Fin (4 ^ 2)->ℝ) :
  ac 2 (fun z=>(∑ i:Fin 16,∑ j:Fin 16,
   if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj gK f5 i.val j.val) *
    (aa 2 (gg.get [] i.val) z*aa 2 (gg.get [] j.val) z) else 0)*bK 1 (3:ℝ) z) y =
  ∑ oid:Fin 33,aP ir oid.val*ac 2 (fun z=>aa 2 (bj.get [] oid.val) z*bK 1 (3:ℝ) z) y:=by
 have h1:=bl (U:=gK) (Y:=f5) (V2:=gg) (reps:=bj)
  (f:=bK 1 (3:ℝ)) (rowIdxLists:=[(hW.toList.map Prod.fst)]) (expChunks:=[ez])
  n2 rfl (fun k hk z=>by
   s1[List.length_cons,List.length_nil] at hk;have ab:k=0:=by o1
   subst ab;x1 au (n:=2) (nReps:=33) (r:=16) (by d1) (by d1) gh (fun v hv z=>a8 (m:=1) (3:ℝ) v hv z) pz nk z)
  y
 rw[h1];a1 qj rfl;intro oid _;have ak:=a3 nj oid.val (qt _) oid.isLt;change (∑ k:Fin ([ez]).length,aP ([ez][k.val]'k.isLt) oid.val)*_ = _;rw[ak]
def fJ:=fU [")Gd~4#'~D:r~>aU~+0r~)K;~'DZ~&sr~6yg~:s)~%DA~'L)~(HM~/0s~(GG~","+g6~'iA~$Y#~+T)~/DZ~%%G~.-;~V6~){5~'wf~pm~$&r~+-a~&=t~%qj~","(jS~&.Y~.MT~"]
lemma o3:bh [is,iq,ir] fJ 0 33=true:=by d1
def hR:=bv [(0,dN "$~(~>~-=2~Z~%&~$(u~'s~1R~2y~.a~0,~$1J~0H~$4<~3:~"),(1,dN "(~6~1J~.X~"),(2,dN ",~.~-<}~2~$X~$(L~'J~1B~2i~.P~/w~$0}~/{~$3o~2m~"),(3,[29,33]),(4,[83357]),(5,dN "]~_~a~c~1u~1w~/(~/*~"),(6,dN "%(~%.~%,~-/B~-/@~+->~+-<~"),(7,dN "$(w~$(y~*5A6~*5A4~(hsD~(hsB~"),(8,dN "'u~-22~-24~+0.~+00~"),(9,[1309,1313]),(10,[1437]),(11,[1053,1057]),(12,[1181]),(13,dN "$1L~$1N~(h{u~(h{s~"),(14,dN "0J~+8_~+8a~"),(15,[9657,9659]),(16,[1465]),(17,[33,47,303]),(18,[59]),(19,[8635]),(20,[1313,17711]),(21,[1057]),(22,[9403]),(23,[9659])]
def ew:=fU ["%$A~~2dG~~8:Y~$/G~~88N~~Ep#~~~~pm~IG~~7TY~~~~~~~EUG~~~~*5T~","$@M~$Z)~%;l~%;l~~"]
lemma ne:aJ 33 (aw hZ 2 33 24 gI f3 c9 bj hR) ew=true:=by d1
def ip:=fU ["%$A~~2dG~~8:Y~$/G~~88N~~Ep#~~~~pm~IG~~7TY~~~~~~~EUG~~~~*5T~","$@M~$Z)~%;l~%;l~~"]
lemma nd:bh [ew] ip 0 33=true:=by d1
lemma nV:([(hR.toList.map Prod.fst)]).flatten=List.range 24:=by rfl
lemma pq (y:Fin (4 ^ 2)->ℝ) :
  ac 2 (fun z=>(∑ i:Fin 24,∑ j:Fin 24,
   if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj gI f3 i.val j.val) *
    (aa 2 (c9.get [] i.val) z*aa 2 (c9.get [] j.val) z) else 0)*(fun z:Fin (4 ^ 2)->ℝ=>1 - (z ⟨1,by d1⟩) ^ 2) z) y =
  ∑ oid:Fin 33,aP ip oid.val*ac 2 (fun z=>aa 2 (bj.get [] oid.val) z*(fun z:Fin (4 ^ 2)->ℝ=>1 - (z ⟨1,by d1⟩) ^ 2) z) y:=by
 have h1:=bl (U:=gI) (Y:=f3) (V2:=c9) (reps:=bj)
  (f:=(fun z:Fin (4 ^ 2)->ℝ=>1 - (z ⟨1,by d1⟩) ^ 2)) (rowIdxLists:=[(hR.toList.map Prod.fst)]) (expChunks:=[ew])
  nV rfl (fun k hk z=>by
   s1[List.length_cons,List.length_nil] at hk;have ab:k=0:=by o1
   subst ab;x1 au (n:=2) (nReps:=33) (r:=24) (by d1) (by d1) gh (fun v hv z=>bH (m:=1) v hv z) l0 ne z)
  y
 rw[h1];a1 qj rfl;intro oid _;have ak:=a3 nd oid.val (qt _) oid.isLt;change (∑ k:Fin ([ew]).length,aP ([ew][k.val]'k.isLt) oid.val)*_ = _;rw[ak]
def fI:=fU ["%$A~~2dG~~8:Y~$/G~~88N~~Ep#~~~~pm~IG~~7TY~~~~~~~EUG~~~~*5T~","$@M~$Z)~%;l~%;l~~"]
lemma o2:bh [ip] fI 0 33=true:=by d1
def bp:List (List Nat × bA):=gB 1 3
def dZ:=bv [([],af (P 25952),bp,dN "$~&~0D8~(2,~*>,~(:]~*;:~(=N~"),([1],af (P 68852),bp,dN "&~J~1_~.m~"),([1,1],af (P 134724),bp,dN "&~(~4~-=(~1H~2o~.V~/}~"),([1,1,1],af (P 112120),bp,dN "(~0~1D~.R~"),([1,1,1,1],af (P 33024),bp,dN "(~*~,~-<{~1@~2g~.N~/u~"),([1,1,2,2],af (P 26112),bp,dN "4~,~0D>~6~SB)@~1D&~%?T>~s+L~"),([1,1,2,3],af (M 17712),bp,[13,19,25,281]),([1,1,4,4],af (P 15744),bp,dN "B~.~8~RW:}~1L~fwD~.Z~$1*~"),([1,2,2],af (M 80808),bp,dN "4~0DB~SA)k~%>Ti~"),([1,2,3],af (P 96708),bp,dN "J~0~0DB~(59F*~EB0W*~*{:T~E@d+F~)RoT~"),([1,2,4,6],af (P 9600),bp,dN ">~$'CXk~L~&>~"),([1,2,12,15],af (P 18048),bp,dN "N~2~RZB8~(59F7~*;V[~;$rJfQ~(o*x~;$q#?Q~"),([1,4,4],af (P 21936),bp,dN "B~*H~-4]~+2X~"),([2,2],af (M 49224),bp,dN "0D8~4~0D:~(5AX:~SA)o~0DT~%>Tm~r+{~"),([2,2,2,2],af (P 21888),bp,dN "0D:~0D>~0D<~(5AX2~SA)Z~0D@~%>TX~r+g~"),([2,2,2,3],af (M 35424),bp,dN "0DB~(5AX2~(5AX9~Hx/%`~"),([2,2,3,3],af (P 19320),bp,dN "(5AX:~6~(5AX2~(22~(5AX@~;(KeP4~Hx/%g~j_wM2~"),([2,2,4,4],af (P 6480),bp,dN "+(D&~8~+(Cy~S8rX~E>X{V~DoupV~$VlS0~$--H0~"),([2,2,8,8],af (P 34608),bp,dN "SA)o~SB)@~SA)Z~(5AX@~WWD$~*}={~SA)q~SA)s~"),([2,2,8,9],af (M 50112),bp,dN "SA)k~(5AX9~*}={~SA)u~"),([2,2,12,12],af (P 8208),bp,dN "+(D4~:~+(C{~%Z<}2~*>@~(u3{~'-Rf&~X}mD~"),([2,3],af (P 45012),bp,dN "J~(5AX:~(5AXU~Hx/%|~"),([2,3,4,4],af (M 2304),bp,dN "*H~S8rX~*J~%,N~"),([2,3,8,9],af (P 28224),bp,dN "(5AXU~<~(5AX9~RR0-~*}=t~Do,$M~%vKD=a~)Ro_~"),([2,4,6],af (P 19968),bp,dN "+(D<~>~+(C}~S8r_~;I3KrR~(59Ni~Hx(wm~$0F[ns~"),([2,6,8,12],af (M 3456),bp,dN "*A]v~@~*A]Y~Dj(o.~*>9~4*@?L$R~&]uz2R~Hx&z(~"),([2,12,15],af (P 4224),bp,dN "N~(5AXE~*-~(b~"),([4,4],af (M 32880),bp,dN "*0~B~+(D&~S8rc~-4R~mv*~+2N~ox.~"),([4,4,4,4],af (P 13360),bp,dN "*2~*8~*6~goe~-4J~muq~+2F~owu~"),([4,4,5,5],af (P 11600),bp,dN "$+N~D~$+D~S8rg~ix}~*5Cg~iv0~(huu~"),([4,4,6,6],af (P 23424),bp,dN "*?Mi~Do1z>~+(D(~*?Mo~(1Hw~E>W{{~$X8|}~TfOP~"),([4,4,7,7],af (P 12672),bp,dN "&-R~F~&-H~S8re~nw$~RX4u~RU0H~mwH~"),([4,5,6,7],af (M 46464),bp,dN "$,DR-~H~$[/x4~S8ri~;I3KrT~j_oC]~Hx(wo~Rb{7ty~")]
def fe:=fU ["67/~v9H~&WH~6(5~?hm~@)T~?Rg~;^a~Q9a~-nG~RUT~<5m~TWx~*Kx~e}5~","qMl~&*B~.lH~.<N~v:N~,NB~g]M~"]
lemma oS:aJ 22 (aZ hZ 2 22 c5 dZ) fe=true:=by d1
lemma oT:(dZ.toList.all fun it=>a5 (4 ^ 2) it.1 && it.2.2.1.all fun p=>a5 (4 ^ 2) p.1)=true:=by d1
def dY:=bv [([],af (P 8160),ao,[1,3]),([1],af (P 0),ao,[]),([1,1],af (P 63648),ao,[3,5]),([1,1,1],af (P 0),ao,[]),([1,1,1,1],af (P 86112),ao,[5,7]),([1,1,2,2],af (P 4608),ao,[17,9]),([1,1,2,3],af (P 0),ao,[]),([1,1,4,4],af (M 86016),ao,[31,11]),([1,2,2],af (P 0),ao,[]),([1,2,3],af (P 141120),ao,[39,13]),([1,2,4,6],af (P 0),ao,[]),([1,2,12,15],af (P 0),ao,[]),([1,4,4],af (P 0),ao,[]),([2,2],af (M 3456),ao,[108291,17]),([2,2,2,2],af (P 1728),ao,dN "0D:~0D>~"),([2,2,2,3],af (P 0),ao,[]),([2,2,3,3],af (P 83232),ao,dN "(5AX:~6~"),([2,2,4,4],af (P 0),ao,[]),([2,2,8,8],af (P 0),ao,[]),([2,2,8,9],af (P 0),ao,[]),([2,2,12,12],af (P 0),ao,[]),([2,3],af (P 0),ao,[]),([2,3,4,4],af (P 0),ao,[]),([2,3,8,9],af (P 139968),ao,dN "(5AXU~<~"),([2,4,6],af (P 0),ao,[]),([2,6,8,12],af (P 0),ao,[]),([2,12,15],af (P 0),ao,[]),([4,4],af (M 29184),ao,[643,31]),([4,4,4,4],af (P 5376),ao,[645,651]),([4,4,5,5],af (P 6528),ao,[8863,33]),([4,4,6,6],af (P 9216),ao,dN "*?Mi~Do1z>~"),([4,4,7,7],af (P 9216),ao,[25247,35]),([4,5,6,7],af (P 0),ao,[])]
def fd:=fU ["%$A~(]f~*>)~8:Z~$Um~6v#~Ep$~~;mY~7TZ~~%;m~EUH~~~-0*~$Z*~%;m~","~Ep#~~EUH~"]
lemma oP:aJ 22 (aZ hZ 2 22 c5 dY) fd=true:=by d1
lemma oQ:(dY.toList.all fun it=>a5 (4 ^ 2) it.1 && it.2.2.1.all fun p=>a5 (4 ^ 2) p.1)=true:=by d1
def av:IdxTree (List (List Nat × Bool)) :=
 N (N (N (L iV) (L (gA 2))) (N (L iU) (L []))) (N (N (L (jK 2)) (L (cQ 2))) (N (L (gz 2)) (L [])))
def aS :=
 N (N (N (L [1]) (L [1,4,4])) (N (L [1,1,1]) (L []))) (N (N (L [2,3]) (L [2,13,14])) (N (L [1,2,2]) (L [])))
def cj :=
 N (N (N (L 1) (L 8)) (N (L 1) (L 0))) (N (N (L 3) (L 12)) (N (L 6) (L 0)))
def cv :=
 N (N (N (L [0]) (L (dN "~$~g~&~m~,~o~.~"))) (N (L [0]) (L []))) (N (N (L [0,10,8]) (L (dN "$+:~$T~,~DK{~R(~m~R%~n~$Q~-~$~~"))) (N (L [0,651,10,11,8,9]) (L [])))
lemma lj:(av.get [] 0).length=cj.get 0 0:=by d1
lemma ld:aA (4 ^ 2) (av.get [] 0)=true:=by d1
lemma kE:aI hZ 2 true (aS.get [] 0) false (av.get [] 0) (cv.get [] 0)=true:=by d1
lemma li:(av.get [] 1).length=cj.get 0 1:=by d1
lemma lc:aA (4 ^ 2) (av.get [] 1)=true:=by d1
lemma kD:aI hZ 2 true (aS.get [] 1) false (av.get [] 1) (cv.get [] 1)=true:=by d1
lemma lh:(av.get [] 2).length=cj.get 0 2:=by d1
lemma lb:aA (4 ^ 2) (av.get [] 2)=true:=by d1
lemma kC:aI hZ 2 true (aS.get [] 2) false (av.get [] 2) (cv.get [] 2)=true:=by d1
lemma lg:(av.get [] 3).length=cj.get 0 3:=by d1
lemma la:aA (4 ^ 2) (av.get [] 3)=true:=by d1
lemma kB:aI hZ 2 true (aS.get [] 3) false (av.get [] 3) (cv.get [] 3)=true:=by d1
lemma lf:(av.get [] 4).length=cj.get 0 4:=by d1
lemma k9:aA (4 ^ 2) (av.get [] 4)=true:=by d1
lemma kA:aI hZ 2 true (aS.get [] 4) false (av.get [] 4) (cv.get [] 4)=true:=by d1
lemma le:(av.get [] 5).length=cj.get 0 5:=by d1
lemma k8:aA (4 ^ 2) (av.get [] 5)=true:=by d1
lemma kz:aI hZ 2 true (aS.get [] 5) false (av.get [] 5) (cv.get [] 5)=true:=by d1
def dK:=bv [(aS.get [] 0,am 1 (aj bg bd 0 0),al (av.get [] 0),[3]),(aS.get [] 1,am 6 (aj bg bd 0 1),al (av.get [] 0),[39]),(aS.get [] 2,am 2 (aj bg bd 0 2),al (av.get [] 0),[5]),(aS.get [] 3,am 12 (aj bg bd 0 3),al (av.get [] 0),[17]),(aS.get [] 4,am 16 (aj bg bd 0 4),al (av.get [] 0),[31]),(aS.get [] 5,am 24 (aj bg bd 0 5),al (av.get [] 0),[172]),(aS.get [] 1,am 3 (aj bg bd 1 1),al (av.get [] 1),dN "(5AX:~(5AXU~Hx/%|~"),(aS.get [] 2,am 2 (aj bg bd 1 2),al (av.get [] 1),dN "0~1D~.R~"),(aS.get [] 3,am 12 (aj bg bd 1 3),al (av.get [] 1),dN "0DB~SA)k~%>Ti~"),(aS.get [] 4,am 16 (aj bg bd 1 4),al (av.get [] 1),dN "*H~-4]~+2X~"),(aS.get [] 5,am 24 (aj bg bd 1 5),al (av.get [] 1),dN "$0Fdu]~(b~*-~"),(aS.get [] 2,am 1 (aj bg bd 2 2),al (av.get [] 2),[7]),(aS.get [] 3,am 12 (aj bg bd 2 3),al (av.get [] 2),[9]),(aS.get [] 4,am 16 (aj bg bd 2 4),al (av.get [] 2),[11]),(aS.get [] 5,am 24 (aj bg bd 2 5),al (av.get [] 2),[144]),(aS.get [] 3,am 6 (aj bg bd 3 3),al (av.get [] 3),dN "0D>~6~SB)@~1D&~%?T>~s+L~"),(aS.get [] 4,am 16 (aj bg bd 3 4),al (av.get [] 3),dN "8~RW:}~1L~fwD~.Z~$1*~"),(aS.get [] 5,am 24 (aj bg bd 3 5),al (av.get [] 3),dN "r+l~j_o;(~$,@Z_~EBp;(~$*t.{~EAGp(~"),(aS.get [] 4,am 8 (aj bg bd 4 4),al (av.get [] 4),dN "*8~D~Do1z>~F~RX3N~1Z~mu}~.i~"),(aS.get [] 5,am 24 (aj bg bd 4 5),al (av.get [] 4),dN "gow~$MTw~%/@~$,s~','6c~$5;~%:U~*?Zk~"),(aS.get [] 5,am 12 (aj bg bd 5 5),al (av.get [] 5),dN "Hx/%y~(b~S='1~%zMuhP~$'ASz~*-~$RfH~+S~,z~o*>~(5AXO~%6D~")]
def ex:=fU ["~B+`~&da~%5G~A@Y~,1S~cDf~;^`~8J)~,e5~RUS~>NY~2%T~*Ky~e}6~","g@g~'bG~1*5~.<M~RHM~,NA~D**~"]
lemma nf:aJ 22 (aZ hZ 2 22 c5 dK) ex=true:=by d1
lemma ng:(dK.toList.all fun it=>a5 (4 ^ 2) it.1 && it.2.2.1.all fun p=>a5 (4 ^ 2) p.1)=true:=by d1
def lW:=dS "88M~PQ$~~~~~~~~~~~~~~~~~~~~~"
lemma oR:bh [fe,fd,ex] lW 0 22=true:=by d1
lemma oM:fV 22 7 12288 2 lW=true:=by d1
lemma nY:([dZ.toList].flatten).map (fun it=>(it.1,it.2.1,it.2.2.1)) =
 (List.range 33).map (fun k=>(bj.get [] k,af (match (fJ)[k]? with | some s=>s | none=>(false,0)),bp)):=by rfl
lemma nX:([dY.toList].flatten).map (fun it=>(it.1,it.2.1,it.2.2.1)) =
 (List.range 33).map (fun k=>(bj.get [] k,af (match (fI)[k]? with | some s=>s | none=>(false,0)),ao)):=by rfl
lemma mu:([dK.toList].flatten).map (fun it=>(it.1,it.2.1,it.2.2.1)) =
 (dk 6 bg bd av aS cj).map (fun it=>(it.1,it.2.1,it.2.2.1)):=by rfl
lemma p6 (y:Fin (4 ^ 2)->ℝ) :
  ((dZ.toList).map fun it=>an it.2.1*ac 2 (fun z=>aa 2 it.1 z*ag 2 it.2.2.1 z) y).sum=(∑ oid:Fin 22,aP fe oid.val*ac 2 (aa 2 (c5.get [] oid.val)) y):=by
 have h0:=ci (n:=2) (nReps:=22) (by d1) (by d1) gh oT oS y;rw[h0]
lemma p5 (y:Fin (4 ^ 2)->ℝ) :
  ((dY.toList).map fun it=>an it.2.1*ac 2 (fun z=>aa 2 it.1 z*ag 2 it.2.2.1 z) y).sum=(∑ oid:Fin 22,aP fd oid.val*ac 2 (aa 2 (c5.get [] oid.val)) y):=by
 have h0:=ci (n:=2) (nReps:=22) (by d1) (by d1) gh oQ oP y;rw[h0]
lemma pF (y:Fin (4 ^ 2)->ℝ) :
  ((dK.toList).map fun it=>an it.2.1*ac 2 (fun z=>aa 2 it.1 z*ag 2 it.2.2.1 z) y).sum=(∑ oid:Fin 22,aP ex oid.val*ac 2 (aa 2 (c5.get [] oid.val)) y):=by
 have h0:=ci (n:=2) (nReps:=22) (by d1) (by d1) gh ng nf y;rw[h0]
lemma bQ:1 < 4 ^ 2:=by d1
noncomputable def pM (i:Fin 6) (z:Fin (4 ^ 2)->ℝ):ℝ :=
 match i.val with
 | 0=>z ⟨1,bQ⟩
 | 1=>dP 2 bQ z
 | 2=>(z ⟨1,bQ⟩) ^ 3
 | 3=>z ⟨1,bQ⟩*(((aG 2 z*aG 2 z).trace).re / (2 ^ 2:ℝ))
 | 4=>z ⟨1,bQ⟩*(((bo 2 z*bo 2 z).trace).re / (2 ^ 2:ℝ))
 | _=>f0 2 z
noncomputable def eO (z:Fin (4 ^ 2)->ℝ):ℝ :=
 ∑ i:Fin 6,∑ j:Fin 6,if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj bg bd i.val j.val)*(pM i z*pM j z) else 0
noncomputable def iT (z:Fin (4 ^ 2)->ℝ):ℝ :=
 (∑ i:Fin 24,∑ j:Fin 24,if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj gL f6 i.val j.val)*(aa 2 (c9.get [] i.val) z*aa 2 (c9.get [] j.val) z) else 0)*bK 1 (3:ℝ) z
noncomputable def iR (z:Fin (4 ^ 2)->ℝ):ℝ :=
 (∑ i:Fin 16,∑ j:Fin 16,if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj gJ f4 i.val j.val)*(aa 2 (gf.get [] i.val) z*aa 2 (gf.get [] j.val) z) else 0)*bK 1 (3:ℝ) z
noncomputable def iS (z:Fin (4 ^ 2)->ℝ):ℝ :=
 (∑ i:Fin 16,∑ j:Fin 16,if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj gK f5 i.val j.val)*(aa 2 (gg.get [] i.val) z*aa 2 (gg.get [] j.val) z) else 0)*bK 1 (3:ℝ) z
noncomputable def iQ (z:Fin (4 ^ 2)->ℝ):ℝ :=
 (∑ i:Fin 24,∑ j:Fin 24,if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj gI f3 i.val j.val)*(aa 2 (c9.get [] i.val) z*aa 2 (c9.get [] j.val) z) else 0)*(1 - (z ⟨1,bQ⟩) ^ 2)
noncomputable def pG (z:Fin (4 ^ 2)->ℝ):ℝ:=eO z+iT z+iR z+iS z+iQ z
lemma qb (y:Fin (4 ^ 2)->ℝ) (hy:bM 2 y):0<=pG y:=by
 have a2:0<=bK 1 (3:ℝ) y:=kG (m:=1) (c_sub:=3) (by n1) np hy;have bc:0<=1 - (y ⟨1,bQ⟩) ^ 2:=fR (m:=1) hy;have ab:0<=eO y:=bt bg bd lV (fun i=>bF lC i.val (qt _) i.isLt) (fun i=>pM i y);have ak:0<=iT y:=sx (bt gL f6 px (fun i=>bF oZ i.val (qt _) i.isLt) (fun i=>aa 2 (c9.get [] i.val) y)) a2
 have ax:0<=iR y:=sx (bt gJ f4 pt (fun i=>bF oV i.val (qt _) i.isLt) (fun i=>aa 2 (gf.get [] i.val) y)) a2;have az:0<=iS y:=sx (bt gK f5 pv (fun i=>bF oX i.val (qt _) i.isLt) (fun i=>aa 2 (gg.get [] i.val) y)) a2;have a0:0<=iQ y:=sx (bt gI f3 pr (fun i=>bF oO i.val (qt _) i.isLt) (fun i=>aa 2 (c9.get [] i.val) y)) bc
 unfold pG;linarith
lemma pW (y:Fin (4 ^ 2)->ℝ):ac 2 iT y+ac 2 iR y+ac 2 iS y =
  (∑ bc:Fin 22,aP fe bc.val*ac 2 (aa 2 (c5.get [] bc.val)) y):=by
 unfold iT iR iS;rw[pw y,ps y,pu y];have ak:(∑ bc:Fin 33,aP is bc.val*ac 2 (fun z=>aa 2 (bj.get [] bc.val) z*bK 1 (3:ℝ) z) y+∑ bc:Fin 33,aP iq bc.val*ac 2 (fun z=>aa 2 (bj.get [] bc.val) z*bK 1 (3:ℝ) z) y+∑ bc:Fin 33,aP ir bc.val*ac 2 (fun z=>aa 2 (bj.get [] bc.val) z*bK 1 (3:ℝ) z) y) =
   ∑ bc:Fin 33,aP fJ bc.val*ac 2 (fun z=>aa 2 (bj.get [] bc.val) z*bK 1 (3:ℝ) z) y:=by
  s1[← qn];a1 qj rfl;intro bc _;have az:=a3 o3 bc.val (qt _) bc.isLt;s1[List.length_cons,List.length_nil,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,List.getElem_cons_zero,List.getElem_cons_succ,sr] at az;rw[← az];ring
 rw[ak];have ab:∀ bc:Fin 33,aP fJ bc.val*ac 2 (fun z=>aa 2 (bj.get [] bc.val) z*bK 1 (3:ℝ) z) y =
   an (af (match (fJ)[bc.val]? with | some s=>s | none=>(false,0)))*ac 2 (fun z=>aa 2 (bj.get [] bc.val) z*ag 2 bp z) y:=by
  intro bc;have a0:(fun z=>aa 2 (bj.get [] bc.val) z*bK 1 (3:ℝ) z) =
    fun z=>aa 2 (bj.get [] bc.val) z*ag 2 bp z:=by
   funext z;rw[show ag 2 bp z=bK 1 (3:ℝ) z from eZ 1 3 z]
  rw[a0,ck];cases h:(fJ)[bc.val]? <;> simp[aP,h,a6]
 simp_rw [ab];rw[← p6 y];have ax:(((dZ.toList).map fun it=>an it.2.1*ac 2 (fun z=>aa 2 it.1 z*ag 2 it.2.2.1 z) y).sum) =
   (([dZ.toList].flatten).map fun it=>an it.2.1*ac 2 (fun z=>aa 2 it.1 z*ag 2 it.2.2.1 z) y).sum:=by
  s1[q0,q2,q9]
 rw[ax];have a2:=sm (fun l=>(l.map fun p=>an p.2.1*ac 2 (fun z=>aa 2 p.1 z*ag 2 p.2.2 z) y).sum) nY;s1[q4] at a2;rw[show (List.map (fun it=>an it.2.1*ac 2 (fun z=>aa 2 it.1 z*ag 2 it.2.2.1 z) y) [dZ.toList].flatten).sum =
   (List.map (fun k=>an (af (match (fJ)[k]? with | some s=>s | none=>(false,0)))*ac 2 (fun z=>aa 2 (bj.get [] k) z*ag 2 bp z) y) (List.range 33)).sum from a2]
 rw[qD (fun k=>an (af (match (fJ)[k]? with | some s=>s | none=>(false,0)))*ac 2 (fun z=>aa 2 (bj.get [] k) z*ag 2 bp z) y) 33,← qU _ qX];rw[show (List.range 33).toFinset=Finset.range 33 by ext x;simp]
lemma pV (y:Fin (4 ^ 2)->ℝ):ac 2 iQ y =
  (∑ bc:Fin 22,aP fd bc.val*ac 2 (aa 2 (c5.get [] bc.val)) y):=by
 unfold iQ;rw[pq y];have ak:(∑ bc:Fin 33,aP ip bc.val*ac 2 (fun z=>aa 2 (bj.get [] bc.val) z*(1 - (z ⟨1,bQ⟩) ^ 2)) y) =
   ∑ bc:Fin 33,aP fI bc.val*ac 2 (fun z=>aa 2 (bj.get [] bc.val) z*(1 - (z ⟨1,bQ⟩) ^ 2)) y:=by
  a1 qj rfl;intro bc _
  have az:=a3 o2 bc.val (qt _) bc.isLt;s1[List.length_cons,List.length_nil,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,List.getElem_cons_zero,List.getElem_cons_succ,sr] at az;rw[← az]
 rw[ak];have ab:∀ bc:Fin 33,aP fI bc.val*ac 2 (fun z=>aa 2 (bj.get [] bc.val) z*(1 - (z ⟨1,bQ⟩) ^ 2)) y =
   an (af (match (fI)[bc.val]? with | some s=>s | none=>(false,0)))*ac 2 (fun z=>aa 2 (bj.get [] bc.val) z*ag 2 ao z) y:=by
  intro bc;have a0:(fun z=>aa 2 (bj.get [] bc.val) z*(1 - (z ⟨1,bQ⟩) ^ 2)) =
    fun z=>aa 2 (bj.get [] bc.val) z*ag 2 ao z:=by
   funext z;rw[eY bQ z]
  rw[a0,ck];cases h:(fI)[bc.val]? <;> simp[aP,h,a6]
 simp_rw [ab];rw[← p5 y];have ax:(((dY.toList).map fun it=>an it.2.1*ac 2 (fun z=>aa 2 it.1 z*ag 2 it.2.2.1 z) y).sum) =
   (([dY.toList].flatten).map fun it=>an it.2.1*ac 2 (fun z=>aa 2 it.1 z*ag 2 it.2.2.1 z) y).sum:=by
  s1[q0,q2,q9]
 rw[ax];have a2:=sm (fun l=>(l.map fun p=>an p.2.1*ac 2 (fun z=>aa 2 p.1 z*ag 2 p.2.2 z) y).sum) nX;s1[q4] at a2;rw[show (List.map (fun it=>an it.2.1*ac 2 (fun z=>aa 2 it.1 z*ag 2 it.2.2.1 z) y) [dY.toList].flatten).sum =
   (List.map (fun k=>an (af (match (fI)[k]? with | some s=>s | none=>(false,0)))*ac 2 (fun z=>aa 2 (bj.get [] k) z*ag 2 ao z) y) (List.range 33)).sum from a2]
 rw[qD (fun k=>an (af (match (fI)[k]? with | some s=>s | none=>(false,0)))*ac 2 (fun z=>aa 2 (bj.get [] k) z*ag 2 ao z) y) 33,← qU _ qX];rw[show (List.range 33).toFinset=Finset.range 33 by ext x;simp]
lemma qa (y:Fin (4 ^ 2)->ℝ):ac 2 eO y =
   (∑ oid:Fin 22,aP ex oid.val*ac 2 (aa 2 (c5.get [] oid.val)) y):=by
 have ak:=e0 (n:=2) (r:=6) (stabOnly:=true) bQ gh
   (U:=bg) (Y:=bd) (polyLists:=av) (m0s:=aS) (lens:=cj) (cWits:=cv) (P:=pM)
   (fun i z=>by
     fin_cases i
     . x1 (eX bQ z).symm
     . x1 (e8 bQ z).symm
     . x1 (eW bQ z).symm
     . x1 (eF bQ z).symm
     . x1 (eG bQ z).symm
     . x1 (eL bQ z).symm)
   (fun j v hv z=>by
     have hv':ad 2 1 v.val=false:=hv rfl;have az:as (ba 2 v) z ⟨1,bQ⟩=z ⟨1,bQ⟩:=by
       unfold as;rw[cA bQ v hv'];simp
     fin_cases j
     . x1 az
     . x1 e3 bQ v hv' z
     . change (as (ba 2 v) z ⟨1,bQ⟩) ^ 3=(z ⟨1,bQ⟩) ^ 3;rw[az]
     . change as (ba 2 v) z ⟨1,bQ⟩*_ = z ⟨1,bQ⟩*_;rw[az,fA bQ v hv' z]
     . change as (ba 2 v) z ⟨1,bQ⟩*_ = z ⟨1,bQ⟩*_;rw[az,fz bQ v hv' z]
     . x1 fY bQ v hv' z)
   (fun i=>by fin_cases i;x1 ld;x1 lc;x1 lb;x1 la;x1 k9;x1 k8)
   (fun i=>by fin_cases i;x1 lj;x1 li;x1 lh;x1 lg;x1 lf;x1 le)
   (fun i=>by fin_cases i;x1 kE;x1 kD;x1 kC;x1 kB;x1 kA;x1 kz) y
 rw[show ac 2 eO y=_ from ak];rw[← pF y];have ab:(((dK.toList).map fun it=>an it.2.1*ac 2 (fun z=>aa 2 it.1 z*ag 2 it.2.2.1 z) y).sum) =
     (([dK.toList].flatten).map fun it=>an it.2.1*ac 2 (fun z=>aa 2 it.1 z*ag 2 it.2.2.1 z) y).sum:=by
   s1[q0,q2,q9]
 rw[ab];have a0:=sm (fun l=>(l.map fun p=>an p.2.1*ac 2 (fun z=>aa 2 p.1 z*ag 2 p.2.2 z) y).sum) mu;s1[q4] at a0;x1 a0.symm
theorem no:∀ y:Fin (4 ^ 2)->ℝ,bM 2 y->∑ a:Fin (4 ^ 2),(y a) ^ 2<=(7:ℝ):=by
 have ax:∀ y,ac 2 pG y=((7*12288:Nat):ℝ) - (((4 ^ 2 - 1)*12288:Nat):ℝ)*ac 2 (fun z=>(z ⟨1,bQ⟩) ^ 2) y:=by
  intro y;have ab:ac 2 pG y=ac 2 eO y+ac 2 iT y+ac 2 iR y+ac 2 iS y+ac 2 iQ y:=by
   unfold pG;s1[fO]
  have ak:ac 2 pG y=(∑ oid:Fin 22,aP fe oid.val*ac 2 (aa 2 (c5.get [] oid.val)) y)+(∑ oid:Fin 22,aP fd oid.val*ac 2 (aa 2 (c5.get [] oid.val)) y)+(∑ oid:Fin 22,aP ex oid.val*ac 2 (aa 2 (c5.get [] oid.val)) y):=by
   linarith [ab,pW y,pV y,qa y]
  have az:ac 2 pG y=∑ oid:Fin 22,aP lW oid.val*ac 2 (aa 2 (c5.get [] oid.val)) y:=by
   rw[ak];s1[← qn];a1 qj rfl;intro oid _;have a0:=a3 oR oid.val (qt _) oid.isLt;s1[List.length_cons,List.length_nil,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,List.getElem_cons_zero,List.getElem_cons_succ,sr] at a0;rw[← a0];ring
  rw[az];x1 gc bQ (by d1) (by d1) (by d1) oM y
 x1 dq (n:=2) (target_c:=7) (lcm:=12288) bQ (by d1) qb ax
def aF:=cL [] 6 [[],[1],[1,1],[1,1,1],[1,1,1,1],[1,1,2,2],[1,1,2,3],[1,1,8,8],[1,2,2],[1,2,3],[1,2,4,6],[1,2,4,7],[1,2,8,10],[1,2,24,27],[1,8,8],[2,2],[2,2,2,2],[2,2,2,3],[2,2,3,3],[2,2,4,4],[2,2,4,5],[2,2,8,8],[2,2,16,16],[2,2,16,17],[2,2,24,24],[2,3],[2,3,4,5],[2,3,8,8],[2,3,16,17],[2,4,6],[2,4,7],[2,4,10,12],[2,5,10,12],[2,8,10],[2,10,16,24],[2,24,27],[3,5,10,12],[4,6,32,34],[4,6,32,35],[8,8],[8,8,8,8],[8,8,9,9],[8,8,10,10],[8,8,11,11],[8,9,10,11],[8,10,12,14],[8,10,13,15]]
def aY:=cL [] 6 [[],[1,1],[1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,2,2],[1,1,1,1,8,8],[1,1,1,2,3],[1,1,1,2,4,7],[1,1,1,2,24,27],[1,1,2,2],[1,1,2,2,3,3],[1,1,2,2,4,4],[1,1,2,2,8,8],[1,1,2,2,24,24],[1,1,2,3,4,5],[1,1,2,3,16,17],[1,1,2,4,6],[1,1,2,4,10,12],[1,1,2,8,10],[1,1,2,10,16,24],[1,1,3,5,10,12],[1,1,4,6,32,34],[1,1,8,8],[1,1,8,8,9,9],[1,1,8,8,11,11],[1,1,8,9,10,11],[1,1,8,10,12,14],[1,1,8,10,13,15],[1,2,3],[1,2,3,4,8,12],[1,2,3,8,16,24],[1,2,4,7],[1,2,5,10,12],[1,2,24,27],[2,4,7,8,49,56],[2,4,7,16,32,49],[2,5,24,25,27,29]]
def bL:=cL [] 7 [[],[1],[1,1],[2,2],[3,3],[4,4],[5,5],[6,6],[7,7],[8,8],[9,9],[10,10],[11,11],[12,12],[13,13],[14,14],[15,15],[16,16],[17,17],[18,18],[19,19],[20,20],[21,21],[22,22],[23,23],[24,24],[25,25],[26,26],[27,27],[28,28],[29,29],[30,30],[31,31],[32,32],[33,33],[34,34],[35,35],[36,36],[37,37],[38,38],[39,39],[40,40],[41,41],[42,42],[43,43],[44,44],[45,45],[46,46],[47,47],[48,48],[49,49],[50,50],[51,51],[52,52],[53,53],[54,54],[55,55],[56,56],[57,57],[58,58],[59,59],[60,60],[61,61],[62,62],[63,63],[2,3],[4,5],[6,7],[8,9],[10,11],[12,13],[14,15],[16,17],[18,19],[20,21],[22,23],[24,25],[26,27],[28,29],[30,31],[32,33],[34,35],[36,37],[38,39],[40,41],[42,43],[44,45],[46,47],[48,49],[50,51],[52,53],[54,55],[56,57],[58,59],[60,61],[62,63]]
lemma bT:b4 (4 ^ 3) bL=true:=by d1
def cJ:=cL [] 6 [[2],[3],[1,2],[1,3],[4,6],[4,7],[5,6],[5,7],[8,10],[8,11],[9,10],[9,11],[12,14],[12,15],[13,14],[13,15],[16,18],[16,19],[17,18],[17,19],[20,22],[20,23],[21,22],[21,23],[24,26],[24,27],[25,26],[25,27],[28,30],[28,31],[29,30],[29,31],[32,34],[32,35],[33,34],[33,35],[36,38],[36,39],[37,38],[37,39],[40,42],[40,43],[41,42],[41,43],[44,46],[44,47],[45,46],[45,47],[48,50],[48,51],[49,50],[49,51],[52,54],[52,55],[53,54],[53,55],[56,58],[56,59],[57,58],[57,59],[60,62],[60,63],[61,62],[61,63]]
lemma gd:b4 (4 ^ 3) cJ=true:=by d1
def cK:=cL [] 6 [[8],[9],[1,8],[1,9],[2,10],[2,11],[3,10],[3,11],[4,12],[4,13],[5,12],[5,13],[6,14],[6,15],[7,14],[7,15],[16,24],[16,25],[17,24],[17,25],[18,26],[18,27],[19,26],[19,27],[20,28],[20,29],[21,28],[21,29],[22,30],[22,31],[23,30],[23,31],[32,40],[32,41],[33,40],[33,41],[34,42],[34,43],[35,42],[35,43],[36,44],[36,45],[37,44],[37,45],[38,46],[38,47],[39,46],[39,47],[48,56],[48,57],[49,56],[49,57],[50,58],[50,59],[51,58],[51,59],[52,60],[52,61],[53,60],[53,61],[54,62],[54,63],[55,62],[55,63]]
lemma ge:b4 (4 ^ 3) cK=true:=by d1
def k7:=cL 0 2 (dN "$(L%kY~%<G9K>~+HCGE9~")
def a4:=lJ k7 1 [[256,129],[1]]
def a7:=gb 2 [[1984,2433],[128],[129]]
def mB:=gb 1 [[2304],[640,385]]
lemma lA:bU 2 a7 0 3=true:=by d1
lemma lz:aD 2 a4 mB 65536 9572135731200 0 2=true:=by d1
lemma lP:∀ x:Fin 2->ℝ,0<=∑ a:Fin 2,∑ b:Fin 2,x a*a6 (eC a4 a.val b.val)*x b :=
 bZ (S:=256) (lcm:=9572135731200) (by d1) (fun i=>by
  x1 ar lz i.val (qt _) i.isLt)
def kY:=cL 0 4 (aN ["'P&5+G~/r03Sc~;_ETQP~FpP9`c~ZjZHHY~&U=q;#u~'(Fs4oY~*dYa#|Y~","*r:q`^u~/;{^?;#~"])
def aB:=lJ kY 2 [dN "/l~.F~(d~%s~",[897,642,195],[770,451],[3]]
def aC:=gb 3 [[192,1858,1987],[257,322,387],[128],[129],[130],[387],[131]]
def mA:=gb 2 [[1731328],dN "$R%+~$,e_~",dN "-kE~$>|@~CeK~",dN "'iQ~.t8~'$|~$e(~"]
lemma ly:bU 4 aC 0 7=true:=by d1
lemma lx:aD 4 aB mA 268435456 9572135731200 0 4=true:=by d1
lemma lO:∀ x:Fin 4->ℝ,0<=∑ a:Fin 4,∑ b:Fin 4,x a*a6 (eC aB a.val b.val)*x b :=
 bZ (S:=16384) (lcm:=9572135731200) (by d1) (fun i=>by
  x1 ar lx i.val (qt _) i.isLt)
def nU:=cL 0 5 (aN ["%i@n##~,p$)l#~/5+?H5~0D|)OG~4<^d<5~5Y*E##~5ef2=l~7'1o$Y~","@S&7G#~B&bOx5~C9w^##~DtRtDl~HE7+1G~RG@lHY~Z$#h##~aPg^/l~","$)zXj##~$J$dW##~$M3Q@YY~${,Fj##~%2xG[8#~&>AivtY~'%.2A##~","*c2`?,Y~:JZn[##~QnZG/{#~$)b]E:NY~"])
def bR:=lJ nU 6 [aN ["G|~FV~@3~@4~@5~>*~>+~>,~>-~@:~@;~@<~@=~@>~>3~>4~>5~>6~@C~@D~","@E~@F~@G~@H~>=~>>~>?~>@~@M~@N~@O~@P~@Q~@R~@S~>H~>I~>J~>K~>L~","D1~D2~D3~D4~D5~D6~D7~D9~D:~D;~D<~D?~D@~DA~DB~"],aN ["E0~:O~:P~:Q~6{~6|~6}~7#~:V~:W~:X~:Y~:Z~7)~7*~7+~7,~:`~:a~:b~",":c~:d~:e~73~74~75~76~:j~:k~:l~:m~:n~:o~:p~7>~7?~7@~7A~7B~A?~","A@~AA~AB~AC~AD~AE~AG~AH~AI~AJ~AM~AN~AO~AP~"],aN ["8C~($~(%~i~j~k~l~%y~%z~%{~%|~%}~r~s~t~u~(3~(4~(5~(6~(7~(8~|~","}~$#~$$~&1~&2~&3~&4~&5~&6~&7~$,~$-~$.~$/~$0~=h~0:~0;~3o~3p~","3q~3r~0A~0B~0C~0D~3z~3{~3|~3}~"],aN ["8D~(%~i~j~k~l~(*~(+~(,~(-~(.~r~s~t~u~&'~&(~&)~&*~&+~&,~|~}~","$#~$$~&1~&2~&3~&4~&5~&6~&7~$,~$-~$.~$/~$0~09~=i~0;~0<~0=~0>~","0?~3t~3u~3v~3w~3z~3{~3|~3}~"],aN ["8E~i~j~k~l~%y~%z~%{~%|~%}~r~s~t~u~&'~&(~&)~&*~&+~&,~|~}~$#~","$$~(=~(>~(?~(@~(A~(B~(C~$,~$-~$.~$/~$0~09~0:~=j~3o~3p~3q~3r~","3t~3u~3v~3w~0G~0H~0I~0J~"],aN ["-$~+Y~+Z~+[~m~n~o~p~q~+b~+c~+d~+e~v~w~x~y~z~{~+l~+m~+n~+o~","$%~$&~$'~$(~$)~$*~$+~+w~+x~+y~*S~+{~1`~1a~1b~1c~1d~1e~1f~1h~","1i~1j~1k~1n~1o~1p~1q~"],aN ["-%~+Z~+[~m~n~o~p~q~*;~*<~*=~*>~v~w~x~y~z~{~+l~+m~+n~+o~$%~","$&~$'~$(~$)~$*~$+~*P~*Q~*R~+z~*T~1`~1a~1b~1c~1d~1e~1f~1h~1i~","1j~1k~1n~1o~1p~1q~"],aN ["-&~+[~m~n~o~p~q~+b~+c~+d~+e~v~w~x~y~z~{~*E~*F~*G~*H~$%~$&~","$'~$(~$)~$*~$+~*P~*Q~*R~+z~*T~1`~1a~1b~1c~1d~1e~1f~1h~1i~1j~","1k~1n~1o~1p~1q~"],aN ["-'~m~n~o~p~q~*;~*<~*=~*>~v~w~x~y~z~{~*E~*F~*G~*H~$%~$&~$'~","$(~$)~$*~$+~+w~+x~+y~*S~+{~1`~1a~1b~1c~1d~1e~1f~1h~1i~1j~1k~","1n~1o~1p~1q~"],aN ["8J~%z~(,~%|~%}~r~s~t~u~(3~&(~(5~(6~&+~&,~|~}~$#~$$~(=~&2~&3~","(@~(A~&6~&7~$,~$-~$.~$/~$0~3l~0:~3n~=k~3p~0>~3r~0A~3u~0C~3w~","0G~3{~0I~3}~"],aN ["8K~%{~(-~(.~r~s~t~u~(3~&(~(5~(6~&+~&,~|~}~$#~$$~&1~(>~(?~&4~","&5~(B~(C~$,~$-~$.~$/~$0~3l~0:~3n~3o~=l~3q~0?~0A~3u~0C~3w~3z~","0H~3|~0J~"],aN ["8L~%|~%}~r~s~t~u~&'~(4~&)~&*~(7~(8~|~}~$#~$$~&1~(>~(?~&4~&5~","(B~(C~$,~$-~$.~$/~$0~3l~0:~3n~0<~3p~=m~3r~3t~0B~3v~0D~3z~0H~","3|~0J~"],aN ["8M~5]~r~s~t~u~&'~(4~&)~&*~(7~(8~|~}~$#~$$~(=~&2~&3~(@~(A~&6~","&7~$,~$-~$.~$/~$0~3l~0:~3n~3o~0=~3q~=n~3t~0B~3v~0D~0G~3{~0I~","3}~"],aN ["8N~r~s~t~u~&'~(4~&)~&*~(7~(8~|~}~$#~$$~(=~&2~&3~(@~(A~&6~&7~","$,~$-~$.~$/~$0~3l~0:~3n~3o~0=~3q~=n~3t~0B~3v~0D~0G~3{~0I~3}~"],aN ["--~*<~+d~*>~v~w~x~y~z~{~+l~*F~+n~*H~$%~$&~$'~$(~$)~$*~$+~+w~","*Q~+y~+z~*T~1`~1a~1b~1c~1d~1e~1f~1h~1i~1j~1k~1n~1o~1p~1q~"],aN ["-.~*=~+e~v~w~x~y~z~{~+l~*F~+n~*H~$%~$&~$'~$(~$)~$*~$+~*P~+x~","*R~*S~+{~1`~1a~1b~1c~1d~1e~1f~1h~1i~1j~1k~1n~1o~1p~1q~"],aN ["-/~*>~v~w~x~y~z~{~*E~+m~*G~+o~$%~$&~$'~$(~$)~$*~$+~*P~+x~*R~","*S~+{~1`~1a~1b~1c~1d~1e~1f~1h~1i~1j~1k~1n~1o~1p~1q~"],aN ["-0~v~w~x~y~z~{~*E~+m~*G~+o~$%~$&~$'~$(~$)~$*~$+~+w~*Q~+y~+z~","*T~1`~1a~1b~1c~1d~1e~1f~1h~1i~1j~1k~1n~1o~1p~1q~"],aN ["8S~(4~&)~&*~&+~&,~|~}~$#~$$~(=~(>~(?~&4~&5~&6~&7~$,~$-~$.~","$/~$0~09~3m~3n~0<~0=~3q~3r~=p~0B~3v~3w~0G~0H~3|~3}~"],aN ["8T~&)~&*~&+~&,~|~}~$#~$$~&1~&2~&3~(@~(A~(B~(C~$,~$-~$.~$/~","$0~09~3m~3n~3o~3p~0>~0?~0A~=q~3v~3w~3z~3{~0I~0J~"],aN ["8U~5e~(7~(8~|~}~$#~$$~&1~&2~&3~(@~(A~(B~(C~$,~$-~$.~$/~$0~","09~3m~3n~0<~0=~3q~3r~3t~3u~=r~0D~3z~3{~0I~0J~"],aN ["8V~(7~(8~|~}~$#~$$~&1~&2~&3~(@~(A~(B~(C~$,~$-~$.~$/~$0~09~","3m~3n~0<~0=~3q~3r~3t~3u~=r~0D~3z~3{~0I~0J~"],aN ["8W~5g~|~}~$#~$$~(=~(>~(?~&4~&5~&6~&7~$,~$-~$.~$/~$0~09~3m~","3n~3o~3p~0>~0?~3t~3u~0C~=s~0G~0H~3|~3}~"],aN ["8X~|~}~$#~$$~(=~(>~(?~&4~&5~&6~&7~$,~$-~$.~$/~$0~09~3m~3n~","3o~3p~0>~0?~3t~3u~0C~=s~0G~0H~3|~3}~"],aN ["-7~+m~*G~*H~$%~$&~$'~$(~$)~$*~$+~+w~+x~*R~+z~*T~1`~1a~1b~1c~","1d~1e~1f~1h~1i~1j~1k~1n~1o~1p~1q~"],aN ["-8~*G~*H~$%~$&~$'~$(~$)~$*~$+~*P~*Q~+y~*S~+{~1`~1a~1b~1c~1d~","1e~1f~1h~1i~1j~1k~1n~1o~1p~1q~"],aN ["-9~+o~$%~$&~$'~$(~$)~$*~$+~*P~*Q~+y~*S~+{~1`~1a~1b~1c~1d~1e~","1f~1h~1i~1j~1k~1n~1o~1p~1q~"],aN ["-:~$%~$&~$'~$(~$)~$*~$+~+w~+x~*R~+z~*T~1`~1a~1b~1c~1d~1e~1f~","1h~1i~1j~1k~1n~1o~1p~1q~"],aN ["8^~&2~&3~&4~&5~(B~(C~$,~$-~$.~$/~$0~3l~3m~0;~0<~3p~3q~0?~0A~","3u~3v~0D~=v~3{~3|~0J~"],aN ["8_~5n~(@~(A~&6~&7~$,~$-~$.~$/~$0~3l~3m~0;~3o~0=~0>~3r~0A~3u~","3v~0D~3z~=w~0I~3}~"],aN ["8`~(@~(A~&6~&7~$,~$-~$.~$/~$0~3l~3m~0;~3o~0=~0>~3r~0A~3u~3v~","0D~3z~=w~0I~3}~"],aN ["8a~5p~&6~&7~$,~$-~$.~$/~$0~3l~3m~0;~0<~3p~3q~0?~3t~0B~0C~3w~","3z~0H~=x~3}~"],aN ["8b~&6~&7~$,~$-~$.~$/~$0~3l~3m~0;~0<~3p~3q~0?~3t~0B~0C~3w~3z~","0H~=x~3}~"],aN ["8c~5r~$,~$-~$.~$/~$0~3l~3m~0;~3o~0=~0>~3r~3t~0B~0C~3w~0G~3{~","3|~=y~"],aN ["8d~$,~$-~$.~$/~$0~3l~3m~0;~3o~0=~0>~3r~3t~0B~0C~3w~0G~3{~3|~","=y~"],dN "-B~*Q~*R~*S~+{~1`~1a~1b~1c~1d~1e~1f~1h~1i~1j~1k~1n~1o~1p~1q~",dN "-C~+y~+z~*T~1`~1a~1b~1c~1d~1e~1f~1h~1i~1j~1k~1n~1o~1p~1q~",dN "-D~+z~*T~1`~1a~1b~1c~1d~1e~1f~1h~1i~1j~1k~1n~1o~1p~1q~",dN "-E~).~1`~1a~1b~1c~1d~1e~1f~1h~1i~1j~1k~1n~1o~1p~1q~",dN "-F~1`~1a~1b~1c~1d~1e~1f~1h~1i~1j~1k~1n~1o~1p~1q~",dN "Bf~58~59~;_~;`~;a~;b~5?~5@~5A~5B~;j~;k~;l~;m~",dN "Bg~59~5:~5;~5<~5=~;d~;e~;f~;g~;j~;k~;l~;m~",dN "Bh~;_~;`~;a~;b~;d~;e~;f~;g~5E~5F~5G~5H~",dN "Bi~;`~5<~;b~5?~;e~5A~;g~5E~;k~5G~;m~",dN "Bj~;a~5=~5?~;e~5A~;g~;j~5F~;l~5H~",dN "Bk~;b~;d~5@~;f~5B~;j~5F~;l~5H~",dN "Bl~;d~5@~;f~5B~5E~;k~5G~;m~",dN ".u~%#~%e~%)~%k~%+~",dN "Bn~5@~;f~;g~5E~5F~;l~;m~",dN "Bo~;f~;g~;j~;k~5G~5H~",dN "Bp~5B~;j~;k~5G~5H~",dN "Bq~5E~5F~;l~;m~",dN ".z~%e~%)~%k~%l~",dN ".{~%j~%*~%+~",dN "Bt~;k~;l~5H~",dN "Bu~5G~;m~",[2872,2233],[2873],[1082,251,188],[1083,188],[1084]]
def cD:=gb 7 [[128,193,204,205,214,215,221,222,223,224,161,162,614,615,238,243,247,248,185],[128],[129],[194,140,141,212,213,157,158,159,160,225,226,232,174,242,183,184,249],[130],[195,204,205,148,149,161,162,233,238,178,185],[131],[196,140,141,150,151,225,226,234,174,179,249],[132],[197,166,167],[133],[198,166,167],[134],[199,166,167],[135],[200,166,167],[136],[201,140,141,212,213,150,151,157,158,225,226,235,174,242,179,183,249],[137],[202,140,141,212,213,150,151,157,158,159,160,353,354,236,174,242,179,183,184,377],[138],[203,140,141,159,160,225,226,237,174,184,249],[139],[140],[141],[206,166,167],[142],[207,166,167],[143],[208,166,167],[144],[209,166,167],[145],[210,148,149,221,222,161,162,240,178,247,185],[146],[211,150,151,157,158,225,226,241,179,183,249],[147],[148],[149],[150],[151],[216,166,167],[152],[217,166,167],[153],[218,166,167],[154],[219,166,167],[155],[220,157,158,159,160,225,226,246,183,184,249],[156],[157],[158],[159],[160],[161],[162],[227,166,167],[163],[228,166,167],[164],[229,166,167],[165],[166],[167],[168],[169],[170],[239,245,250,251,188],[175,244,186,187,252],[239,180,188],[175,181,252],[171],[172],[173],[174],[175,244,181,186,252],[175,244,181,186,187,380],[175,187,252],[175],[176],[177],[178],[179],[180,250,188],[181,186,252],[180],[181],[182],[183],[184],[185],[186,187,252],[186],[187],[188]]
def fF:=gb 6 [[310982784],dN "%=XKp~Ho]F~",dN ",YHb~$/}B~ER5f~",dN ",YHb~$/}B~-m.3~CjuT~",dN ",YHb~$/}B~-m.3~1yU.~@3;p~",dN "+a?x~3}kk~2^%~8](~FEG~*B4:~",dN "+a?x~3}kk~2^%~8](~FEG~&bHw~)BT#~",dN "+a?x~3}kk~2^%~8](~FEG~&bHw~%.5z~(|Z,~",dN "+a?x~3}kk~2^%~8](~FEG~&bHw~%.5z~$P$T~(kG?~",dN ",YHb~$/}B~'a4x~,oi0~%7W?~ukN~R'%~D6X~<d'~C_c:~",dN ",YHb~$/}B~'a4x~,oi0~%7W?~ukN~R'%~D6X~<d'~$-^8~C]|9~",dN ",YHb~$/}B~'a4x~,oi0~%7W?~ukN~R'%~D6X~<d'~2:-T~$]gt~?o->~",aN [",YHb~$/}B~'a4x~,oi0~%7W?~ukN~R'%~D6X~<d'~$-^8~2>D/~%eaH~","?cM/~"],aN [",YHb~$/}B~'a4x~,oi0~%7W?~ukN~R'%~D6X~<d'~$-^8~2>D/~%eaH~","5Kq-~8|o*~"],aN ["+a?x~3}kk~2^%~8](~FEG~&bHw~$bol~$^^w~l}A~'E(~'8;~*'J~)G/~","%|y~(o-Y~"],aN ["+a?x~3}kk~2^%~8](~FEG~&bHw~$bol~$^^w~l}A~'E(~'8;~*'J~)G/~","%|y~iF/~(jP@~"],aN ["+a?x~3}kk~2^%~8](~FEG~&bHw~$bol~$^^w~l}A~'E(~'8;~*'J~)G/~","%|y~$81)~Z3V~(`7t~"],aN ["+a?x~3}kk~2^%~8](~FEG~&bHw~$bol~$^^w~l}A~'E(~'8;~*'J~)G/~","%|y~iF/~$/t:~P1t~(^8c~"],aN [",YHb~$/}B~-m.3~$CZ(~%7W?~ukN~R'%~D6X~<d'~,_Pg~,A7E~&%:X~","%gXQ~$<JN~B8t~>C&~9FM~7NF~@L/1~"],aN [",YHb~$/}B~-m.3~$CZ(~%7W?~ukN~R'%~D6X~<d'~)d:&~)Nu7~*hON~","*(6v~&=1e~DWE~@FP~;)7~9$B~.)L|~>.M.~"],aN [",YHb~$/}B~-m.3~$CZ(~%7W?~ukN~R'%~D6X~<d'~,_Pg~,A7E~&%:X~","%gXQ~$<JN~B8t~>C&~9FM~7NF~(Q|E~(J_4~?Ha1~"],aN [",YHb~$/}B~-m.3~$CZ(~%7W?~ukN~R'%~D6X~<d'~,_Pg~,A7E~&%:X~","%gXQ~$<JN~B8t~>C&~9FM~7NF~(Q|E~(J_4~5(ir~8xM]~"],aN [",YHb~$/}B~-m.3~$CZ(~%7W?~ukN~R'%~D6X~<d'~)d:&~)Nu7~*hON~","*(6v~&=1e~DWE~@FP~;)7~9$B~**eG~&K#_~,JZ=~'K}o~=6e#~"],aN [",YHb~$/}B~-m.3~$CZ(~%7W?~ukN~R'%~D6X~<d'~)d:&~)Nu7~*hON~","*(6v~&=1e~DWE~@FP~;)7~9$B~**eG~&K#_~,JZ=~'K}o~1}]|~8P^:~"],aN ["+a?x~3}kk~2^%~8](~FEG~&bHw~%.5z~$'>u~l}A~'E(~'8;~*'J~)G/~","%|y~$<CE~$.$$~Jbl~G?L~&3)~'}]~%xh~$FF~'w|~%W*~(T:z~"],aN ["+a?x~3}kk~2^%~8](~FEG~&bHw~%.5z~$'>u~l}A~'E(~'8;~*'J~)G/~","%|y~mYr~dJ}~$(f#~{XV~&3)~'}]~%xh~$FF~'w|~%W*~leA~(Nxa~"],aN ["+a?x~3}kk~2^%~8](~FEG~&bHw~%.5z~$'>u~l}A~'E(~'8;~*'J~)G/~","%|y~$<CE~$.$$~Jbl~G?L~&3)~'}]~%xh~$FF~'w|~%W*~6y-~=2N~(S2p~"],aN ["+a?x~3}kk~2^%~8](~FEG~&bHw~%.5z~$'>u~l}A~'E(~'8;~*'J~)G/~","%|y~mYr~dJ}~$(f#~{XV~&3)~'}]~%xh~$FF~'w|~%W*~?kU~2vL~jtE~","(N,@~"],aN [",YHb~$/}B~'a4x~)MHL~*fqv~ukN~R'%~D6X~<d'~,_Pg~*'F7~%+>@~","*(6v~&=1e~DWE~@FP~;)7~9$B~.)L|~%Zk4~'b;p~%6>>~*Z+U~&{Pu~>[?~",":pH~<?b~8xB~<(Tj~"],aN [",YHb~$/}B~'a4x~)MHL~*fqv~ukN~R'%~D6X~<d'~)d:&~,tdE~)nS6~","%gXQ~$<JN~B8t~>C&~9FM~7NF~.;>`~&+Qs~'C.9~%((s~*)3j~&a}$~<^S~","9/m~:QU~7DT~d:j~<D4:~"],aN [",YHb~$/}B~'a4x~)MHL~*fqv~ukN~R'%~D6X~<d'~)d:&~,tdE~)nS6~","%gXQ~$<JN~B8t~>C&~9FM~7NF~.;>`~&+Qs~'C.9~%((s~*)3j~&a}$~<^S~","9/m~:QU~7DT~d:j~0i9H~8>Y1~"],aN [",YHb~$/}B~'a4x~)MHL~*fqv~ukN~R'%~D6X~<d'~,_Pg~*'F7~%+>@~","*(6v~&=1e~DWE~@FP~;)7~9$B~**eG~,ai8~+9(^~&t8_~V2G~=cm~>NQ~",":fL~<4?~8nF~ZrW~)Z|e~&YM-~:y*@~"],aN [",YHb~$/}B~'a4x~)MHL~*fqv~ukN~R'%~D6X~<d'~,_Pg~*'F7~%+>@~","*(6v~&=1e~DWE~@FP~;)7~9$B~**eG~,ai8~+9(^~&t8_~V2G~=cm~>NQ~",":fL~<4?~8nF~ZrW~)Z|e~&YM-~._+o~7vO#~"],aN [",YHb~$/}B~'a4x~)MHL~*fqv~ukN~R'%~D6X~<d'~)d:&~,tdE~)nS6~","%gXQ~$<JN~B8t~>C&~9FM~7NF~)ssd~,6&T~+W69~''L_~$-*3~W7c~<Pf~","9%q~:F3~7:X~)[;?~7ZZ~.7n~z@8~Ud|~;LVR~"],aN [",YHb~$/}B~'a4x~)MHL~*fqv~ukN~R'%~D6X~<d'~)d:&~,tdE~)nS6~","%gXQ~$<JN~B8t~>C&~9FM~7NF~)ssd~,6&T~+W69~''L_~$-*3~W7c~<Pf~","9%q~:F3~7:X~)[;?~7ZZ~.7n~z@8~Ud|~/Iw_~8)$K~"],aN ["+a?x~3}kk~2^%~8](~FEG~&bHw~$bol~$4wq~$FXv~'E(~'8;~*'J~)G/~","%|y~$<CE~^sD~O9G~{XV~&3)~'}]~%xh~$FF~'w|~%W*~leA~5H2~;|n~","e5F~'-+~&t4~%-v~(js~&G/~(CP~&)=~(IPT~"],aN ["+a?x~3}kk~2^%~8](~FEG~&bHw~$bol~$4wq~$FXv~'E(~'8;~*'J~)G/~","%|y~mYr~$3V]~$$1|~G?L~&3)~'}]~%xh~$FF~'w|~%W*~leA~5H2~;|n~","e5F~'-+~&t4~%-v~(js~&G/~(CP~&)=~*c$~(IJr~"],aN ["+a?x~3}kk~2^%~8](~FEG~&bHw~$bol~$4wq~$FXv~'E(~'8;~*'J~)G/~","%|y~$<CE~^sD~O9G~{XV~&3)~'}]~%xh~$FF~'w|~%W*~?kU~i<>~h+^~","2L8~'-+~&t4~%-v~(js~&G/~(CP~&)=~*c$~aSS~(EU$~"],aN ["+a?x~3}kk~2^%~8](~FEG~&@9a~%APO~$^^w~l}A~'E(~'8;~*'J~)G/~","%|y~$<CE~^sD~O9G~{XV~&3)~'}]~%xh~$FF~'w|~%W*~leA~5H2~;|n~","e5F~'-+~&t4~%-v~(js~&G/~(CP~&)=~*c$~aSS~Y5]~(BQz~"],aN ["+a?x~3}kk~2^%~8](~FEG~&bHw~$bol~$4wq~$FXv~'E(~'8;~*'J~)G/~","%|y~mYr~$3V]~$$1|~G?L~&3)~'}]~%xh~$FF~'w|~%W*~?kU~i<>~h+^~","2L8~'-+~&t4~%-v~(js~&G/~(CP~&)=~a^N~)dp~(wg~'s5z~%;WR~"],aN ["D|'3~84bm~k>wS~(OP]~+|{r~&]SL~%+H7~$N&i~$/|d~$Bdi~$>[I~%2W:~","${qz~vxa~$2NO~$%B]~oW`~i2:~'Tzv~)^9c~'A*j~%',.~)PD[~&FLm~","I,9~CuB~EwG~A:q~CZj~ApP~3l1~Ps(~=z`~MOe~;;v~;:P~:sE~8&F~5lr~","}X$~;;k5~"],aN ["D|'3~84bm~>TWA~f#5B~+|{r~&]SL~%+H7~$N&i~$/|d~'Q%a~'CCM~*9JH~",")XA?~&)]V~n07~dv_~X.b~S[D~1<3~<-.~9El~-U}~@?M~2={~JWx~E3T~","G>/~BKR~JLY~.6F~)-%~EQN~7<)~'-q~%D#~=Qs~=,v~9}g~7Uf~$*wy~","(-&M~:{wJ~"],aN ["D|'3~84bm~>TWA~I+Xu~Y]p;~&]SL~%+H7~$N&i~$/|d~$Bdi~$>[I~%2W:~","${qz~vxa~$2NO~$%B]~oW`~i2:~$y7Q~&)%s~$ln+~pq6~&%5f~$W&u~e??~","[G4~_s+~VsL~&qGK~'3|q~%<7f~(_SN~&@Cx~(^,*~&7-z~9Y2~98M~6X{~","4Q9~wIB~(3:n~);R6~9^EA~"],aN ["D|'3~84bm~.j.x~<.A&~(IPv~%CI}~$C5-~z<H~fjG~epMP~`QQ~+{SR~","${qz~vxa~$2NO~$%B]~oW`~i2:~'Tzv~H5o~(af'~%aRN~$/$G~X8$~W4r~","P*s~Rpj~LM6~(Mo1~$^J{~tlr~(qk0~&K*5~MOe~;;v~;:P~:sE~8&F~5lr~","}X$~$(q^~'y@F~$Or~:fjR~"],aN ["D|'3~84bm~.j.x~<.A&~(IPv~%CI}~$C5-~z<H~fjG~%wE}~ejw?~$-[.~",",-gQ~'9_:~$/nU~$#&}~mb#~gIm~'@jf~./s~(>[t~%PI8~Q`j~;CZ~T{A~","N1D~Pm?~Jbw~$?KW~(WH&~&&Q1~$,):~^5G~)+hL~&NB[~7[F~7=S~4ry~","2|=~p/c~$#+S~(B/0~[_p~/8}~:4|d~"],aN ["D|'3~84bm~.j.x~<.A&~(IPv~%CI}~$C5-~z<H~fjG~I^$:~'9bj~XuD(~","${qz~vxa~$2NO~$%B]~oW`~i2:~$y7Q~&}H8~&1Nj~$O;0~'Z3=~%G^w~","V5;~O6_~Qyd~Ka,~$9lp~)3:{~&CnE~>[F~37|~(^,*~&7-z~9Y2~98M~","6X{~4Q9~wIB~$&7/~'y9<~JZ;~)DfF~[H-~9]6.~"],aN ["D|'3~84bm~.j.x~<.A&~(IPv~%CI}~$C5-~z<H~fjG~%wE}~Ii+9~*)C>~","XMef~;wpL~$>i|~$0-2~xG;~q7X~uQf~$P(y~$G5l~_V>~$hF3~v^N~aTn~","X1]~[J'~St_~%Jgf~`f]~D)A~%/ya~$:DE~7|D~.}/~IAc~Hf`~D9i~@e[~","$VXT~$?49~$wFk~$4j%~sMo~%dn;~$08s~+>8d~"],[18106415],aN ["D|'3~84bm~>TWA~&?Z(~(IPv~%CI}~$C5-~z<H~fjG~;JRk~:ZLp~*mo4~","*-)S~&?I,~R2O~L=J~Dl?~AwN~Zw$W~*P*T~%'rl~{:g~&GwC~$j24~X05~","PtH~Se#~M7N~(R0I~(hUT~&/?A~EQN~7<)~'-q~%D#~=Qs~=,v~9}g~7Uf~","$*wy~(-&M~M|u~0xr~'tim~(JSl~Bk~&x6[~9N`?~"],aN ["D|'3~84bm~>TWA~&?Z(~(IPv~%CI}~$C5-~z<H~fjG~4.ss~3TzM~6UY2~","4k,b~+=OP~L7f~G+R~@S?~>&Z~>xSM~SMGg~'-)S~$x`i~d'Q~DI:~Vh'~","Ob@~RL7~L-w~$7=d~$bk*~w35~(_SN~&@Cx~(^,*~&7-z~9Y2~98M~6X{~","4Q9~wIB~(3:n~$w{~NfM~$=X]~ncA~(BjP~(#3)~(@Cx~8[<c~"],aN ["D|'3~84bm~>TWA~&?Z(~(IPv~%CI}~$C5-~z<H~fjG~;JRk~:ZLp~*mo4~","*-)S~&?I,~R2O~L=J~Dl?~AwN~0pQQ~1)xg~WW0v~;mKe~%]3E~$Di,~aBA~","W{V~[8|~SfJ~fI[~bly~E4?~%'=>~$5<I~%6yg~$;2x~HTX~Gz|~CVZ~@-1~","$S`J~%BYd~}7@~{:|~%+6q~%.$Y~wZN~&=k;~QQp~$mtH~*72'~"],aN ["D|'3~84bm~>TWA~&?Z(~(IPv~%CI}~$C5-~z<H~fjG~4.ss~3TzM~6UY2~","4k,b~+=OP~L7f~G+R~@S?~>&Z~51.O~+N0X~:ll/~.8B&~PK.t~:dB}~`on~","WRg~Zi?~S@L~%GKO~%;_R~$8H#~=bN~2b[~'QH~%Wv~HTX~GyU~CU4~@+f~","$S]X~%B[/~n_&~$+JO~$Y_P~$Dv/~$d#i~%.;E~$v@r~A9a~%G;E~*H$0~"],dN "+<y,~:H8)~",dN "+<ym~(q9?~9`5$~",aN ["D|'3~84bm~.j.x~3<tB~6smj~%CI}~$C5-~z<H~fjG~;JRk~4|/-~(Kb:~","4k,b~+=OP~L7f~G+R~@S?~>&Z~>xSM~)vJH~/)*I~(bY}~6(bA~,y>a~$7O~","$)<~$.|~{i~LZ7S~=N{~1HG~>[F~37|~(^,*~&7-z~9Y2~98M~6X{~4Q9~","wIB~$&7/~$B4N~(CFx~((}H~bj|~VHc~(#3)~(@Cx~$N>c~(n4+~&{64~","7F4S~"],aN ["D|'3~84bm~.j.x~3<tB~6smj~%CI}~$C5-~z<H~fjG~4.ss~<&]O~44L8~","*-)S~&?I,~R2O~L=J~Dl?~AwN~?JqG~+-v{~.6TY~(=Nk~4aRx~,7P0~&j3~","&;a~&N3~&#R~$L8r~M]{V~:6EI~%/ya~$:DE~7|D~.}/~IAc~Hf`~D9i~","@e[~$VXT~$?49~$i7i~$b8K~$^Z(~$xo9~$j(N~&<qC~%hv`~$Euk~%KKU~","zzB~a^b~)A5_~"],aN ["D|'3~84bm~.j.x~3<tB~6smj~%CI}~$C5-~z<H~fjG~;JRk~4|/-~(Kb:~","4k,b~+=OP~L7f~G+R~@S?~>&Z~51.O~;@;s~7ih|~,lMm~$cJ?~t(y~s5~","i:~mS~cX~$6w=~3Mo{~+{:/~Hs;.~99}1~'QH~%Wv~HTX~GyU~CU4~@+f~","$S]X~$=v'~$Yb@~$i1E~%.Wk~$=v+~$+cc~%.;E~$v@r~%%fH~$lX+~%|a4~","$>T+~RUk~)Qxl~"],aN ["D|'3~84bm~.j.x~3<tB~6smj~%CI}~$C5-~z<H~fjG~4.ss~<&]O~44L8~","*-)S~&?I,~R2O~L=J~Dl?~AwN~4^m|~:-k@~8[?7~-5Y$~&*Z/~$YrN~'/t~","&Vc~&k[~&=.~3LmQ~92c~/)v~$x:4~$/DQ~J^K4~9]Z;~J;Z~I_1~E(>~","AJ[~$Z%2~$@_Q~$ka6~$M{h~$`VH~%'IS~$U`H~&Y-=~$.C`~$G/$~'7$K~","&ZB<~?z-~&GD8~%SnG~%4^D~"],dN "+<y,~(q8Y~'S?a~95w7~",dN "+<ym~(q9?~'S>{~&cBd~8txN~",dN "+<y,~.eC|~,*=P~...;~,G%2~-it|~"]
lemma oJ:bU 61 cD 0 96=true:=by d1
lemma oI:aD 61 bR fF 1099511627776 9572135731200 0 8=true:=by d1
lemma oH:aD 61 bR fF 1099511627776 9572135731200 8 8=true:=by d1
lemma nS:aD 61 bR fF 1099511627776 9572135731200 16 8=true:=by d1
lemma nR:aD 61 bR fF 1099511627776 9572135731200 24 8=true:=by d1
lemma nQ:aD 61 bR fF 1099511627776 9572135731200 32 8=true:=by d1
lemma nP:aD 61 bR fF 1099511627776 9572135731200 40 8=true:=by d1
lemma nO:aD 61 bR fF 1099511627776 9572135731200 48 8=true:=by d1
lemma nN:aD 61 bR fF 1099511627776 9572135731200 56 5=true:=by d1
lemma pp:∀ x:Fin 61->ℝ,0<=∑ a:Fin 61,∑ b:Fin 61,x a*a6 (eC bR a.val b.val)*x b :=
 bZ (S:=1048576) (lcm:=9572135731200) (by d1) (fun i=>by
   by_cases h0:i.val < 8
   . x1 ar oI i.val (by o1) (by o1)
   by_cases h1:i.val < 16
   . x1 ar oH i.val (by o1) (by o1)
   by_cases h2:i.val < 24
   . x1 ar nS i.val (by o1) (by o1)
   by_cases h3:i.val < 32
   . x1 ar nR i.val (by o1) (by o1)
   by_cases h4:i.val < 40
   . x1 ar nQ i.val (by o1) (by o1)
   by_cases h5:i.val < 48
   . x1 ar nP i.val (by o1) (by o1)
   by_cases h6:i.val < 56
   . x1 ar nO i.val (by o1) (by o1)
   . x1 ar nN i.val (by o1) (by o1))
def nG:=cL 0 5 (aN ["AN]A#~$WMh##~'gI;##~)/+3##~+e%4A#~0(Hf##~4Fm;`#~6|g=##~","7mm{5#~B0(BG#~rMD)x#~$67j/##~$o7o-##~$qGfG##~$t{>Y##~","$zcj+##~%-UJ5##~%vz/5Y#~'NN@n##~'h6PE##~'pe>b##~(*:V`l#~","(?I'=l#~*8oJS##~*t'jNl#~,0=6Xx#~,BUTrG#~0)YX)##~2YF<(5#~","QVf0r##~"])
def cU:=lJ nG 6 [aN ["Jn~?L~Cf~Es~Et~BB~/2~/4~/=~/?~F+~F,~BU~BV~F/~F0~BY~/I~/L~/U~",".s~/Y~"],aN ["L:~J/~G>~G?~1<~3J~3L~3U~3W~GQ~GR~1O~1P~GU~GV~1S~3b~3e~3n~30~","3r~"],dN "L;~1:~1;~G@~3J~3L~3U~3W~1M~1N~GS~GT~1Q~1R~GW~3b~3e~3n~30~3r~",dN "H$~<^~>k~/s~/u~0#~0%~A-~A.~<1~<2~A1~A2~<5~0/~02~0;~1$~0?~",dN "H%~>k~/s~/u~0#~0%~A-~A.~<1~<2~A1~A2~<5~0/~02~0;~1$~0?~",dN "H&~/s~/u~0#~0%~</~<0~A/~A0~<3~<4~A3~0/~02~0;~1$~0?~",dN "%v~%7~.~p~2~t~%L~%N~%O~F~$-~J~$1~",dN "-&~(k~*?~*A~0'~0(~0)~0*~0+~0,~0-~)%~)(~*W~+@~*[~",dN "%x~.~p~2~t~$g~$i~$j~$,~G~$0~K~",dN "-(~*?~*A~0'~0(~0)~0*~0+~0,~0-~+r~+u~*W~+@~*[~",aN ["9r~6@~6A~7(~95~48~49~98~w~y~9I~4L~4M~9L~9M~4P~4Q~9P~$4~$5~","$8~"],dN "9s~7'~6B~47~96~97~4:~@~$(~C~4K~9J~9K~4N~4O~9N~9O~4R~",dN "9t~6B~47~96~97~4:~$&~B~$)~4K~9J~9K~4N~4O~9N~9O~4R~",dN "9u~95~48~49~98~6~8~9I~4L~4M~9L~9M~4P~4Q~9P~N~O~R~",dN "9v~6D~6E~7,~w~y~8d~52~53~8g~8h~56~57~8k~N~O~R~",dN "9w~7+~6F~$&~B~$)~51~8e~8f~54~55~8i~8j~58~",dN "9x~6F~@~$(~C~51~8e~8f~54~55~8i~8j~58~",dN "9y~6~8~8d~52~53~8g~8h~56~57~8k~$4~$5~$8~",dN "-1~(v~0'~0(~0)~0*~0+~0,~0-~*K~*N~)1~,g~)5~",dN "&(~%D~$+~H~$/~L~%Z~$v~%_~",dN "-3~0'~0(~0)~0*~0+~0,~0-~*K~*N~,#~)u~,'~",dN "&*~E~$.~I~$2~$u~%[~$y~",dN "H7~<q~?#~<2~A1~A2~<5~0/~02~0;~1$~0?~",dN "H8~?#~<2~A1~A2~<5~0/~02~0;~1$~0?~",dN "H9~A0~<3~<4~A3~0/~02~0;~1$~0?~",dN "H:~?%~?&~<v~0/~02~0;~1$~0?~",dN "H;~<u~?'~0/~02~0;~1$~0?~",dN "H<~?'~0/~02~0;~1$~0?~",dN "H=~0/~02~0;~1$~0?~",dN "&2~$i~$j~F~$-~$0~K~",dN "-=~+u~*W~+@~*[~",dN "&4~%O~F~$-~$0~K~",[288,99,36,39,104],[929,682,749,686],dN ":/~6X~6Y~7@~8h~56~57~8k~$4~O~R~",dN ":0~7?~6Z~55~8i~8j~58~",dN ":1~6Z~55~8i~8j~58~",dN ":2~8h~56~57~8k~N~$5~$8~",dN ":3~6]~6^~7D~N~$5~$8~",dN ":4~7C~6_~",[2088,1769],dN ":6~$4~O~R~",[938,621,814],[299,236,175],[300,175],[941,494],[942],[303]]
def fE:=gb 6 [[192,129,130,153,154,155,156,365,302],[128],[129],[130],[195,196,197,153,154,155,156],[131],[132],[133],[199,237,174],[198,223,224],[134],[135],[201,237,174],[200,159,160],[136],[137],[138],[139],[140],[141],[142],[143],[144],[145],[147,236,175],[146,173,238],[146],[147],[149,172,239],[148,173,238],[148],[149],[214,215,216,153,154,155,156],[150],[151],[152],[153],[154],[155],[156],[222,237,174],[221,159,160],[157],[158],[225,237,174],[159],[160],[161],[162],[163],[164],[165],[166],[167],[168],[169],[171,172,239],[170,173,238],[170],[171],[172],[173],[174],[175]]
def gG:=gb 6 [[7807104],dN "&@j|~55*V~",dN "'{K7~)4/X~3d4+~",dN "(HHf~%cA,~}E-~(VoT~",dN "(HHf~%cA,~}E-~oBu~(Q0U~",dN "&^G[~?Hs~(7Bh~$yYN~%;<n~'C^$~",[440710],dN "1=G~LPN~_2S~4W{~7Ln~,)H~vM_~",dN "6:'~Us^~",dN "1=G~LPN~_2S~4W{~7Ln~,)H~(aD~v<Z~",[2873994],dN "'.;~(z;~&M2G~$rQc~",dN "'.|~(z|~&M2G~$&?B~$U@M~",dN "&Sl%~feL~FiA~$Q.2~",dN "&_R#~IBq~7T%~b}o~$4(d~",dN "'.;~(z;~&I,3~$DCc~eD1~&t$~><[~$0;F~",dN "'.|~(z|~&I,3~$Cg8~fSG~&t$~><[~6K6~$.JI~",dN "&_R#~IBq~7T%~b}o~/>C~BS6~I1/~$'0k~",dN "1=G~LPN~_2S~4W{~7Ln~,)H~@.8~B5}~jVp~",dN "]d~$3*~]f~%Eu~%+Y~U_~`[~$^,~Y9c~",dN "1=G~LPN~_2S~4W{~7Ln~,)H~@.8~B5}~CKf~b_A~",dN "]d~$3*~]f~%Eu~%+Y~U_~`[~$^,~6YN~UY4~",dN "(HHf~%cA,~}E-~'KF~(2n~TD*~$0pw~$8:{~@?I~S3W~(9:C~",dN "(HHf~%cA,~}E-~'KF~(2n~TD*~$0pw~$8:{~@?I~S3W~$V.G~(#`Z~",dN "&^G[~?Hs~(7Bh~M<u~T4I~<0R~cI2~gxy~4tr~@J-~$^|9~%9h*~'<cr~",dN "&^G[~?Hs~(7Bh~M<u~T4I~<0R~cI2~gxy~4tr~@J-~vVC~$9Da~4|'~'rSD~",aN ["(HHf~%cA,~}E-~'KF~(2n~TD*~$0pw~$8:{~@?I~S3W~ej9~}Rq~?]A~","$DyN~'u$`~"],aN ["(HHf~%cA,~}E-~'KF~(2n~TD*~$0pw~$8:{~@?I~S3W~ej9~}Rq~?]A~","$DyN~%FkK~';]4~"],aN ["&^G[~?Hs~(7Bh~M<u~T4I~<0R~cI2~gxy~4tr~@J-~vVC~$9Da~4|'~%M$k~","%([I~&Q{y~$#$=~"],dN "6:'~0>Y~$@X~%O/~%1>~$jt~SzD~",aN ["1=G~LPN~_2S~4W{~7Ln~,)H~(aD~ca_~+6h~0Q7~%Oz~&G&~sv~%yR~%p=~","'pw~$FM~T%)~"],dN "6:'~0>Y~$A>~%NI~%0X~$kY~-RR~RlV~",dN "6:'~0>Y~$@X~%O/~%1>~$jt~,t]~F6i~CR=~",aN ["1=G~LPN~_2S~4W{~7Ln~,)H~(aD~ca_~+6h~0Q7~%Oz~&G&~sv~%yR~%p=~","'pw~$FM~4m3~P`X~"],dN "&_R#~IBq~7T%~b}o~:3U~+7J~,yM~9X{~'/.~%nm~$..3~",aN ["'.;~%pl~&I,3~$D(a~eyj~&t$~0o?~7DH~;^p~f@~){R~(Z8~`+~8Nt~","$+GV~"],aN ["'.|~%p+~&I,3~$D(a~eyj~&t$~0o?~7DH~;^p~f@~)|8~(Zy~`l~8Nt~@Ag~","$&x+~"],dN "&_R#~IBq~7T%~b}o~:3U~+7J~,yM~9X{~'.H~%oR~;k/~>OB~HD9~zCq~",aN ["&_R#~IBq~7T%~b}o~:3U~+7J~,yM~9X{~'/.~%nm~/<K~'i4~)Ml~130~","$,&O~"],aN ["'.;~%pl~&I,3~$D(a~eyj~&t$~0o?~7DH~;^p~f@~%4>~$hw~,:j~*9M~",".8X~2H)~?0~6KM~$)]@~"],aN ["'.|~%p+~&I,3~$D(a~eyj~&t$~0o?~7DH~;^p~f@~%3X~$h6~,;O~*9M~",".C{~2?S~?0~6KM~D3F~$#h;~"],aN ["&_R#~IBq~7T%~b}o~:3U~+7J~,yM~9X{~'.H~%oR~/jz~'_8~)A#~0p<~","@P#~<s@~H#W~w**~"],aN ["1=G~LPN~_2S~4W{~7Ln~,)H~@.8~B5}~CKf~I:I~%Oz~&G&~sv~%yR~%p=~","'pw~$FM~(P;~&gJ~SUz~"],aN ["]d~$3*~]f~%Eu~%*t~Ty~_v~$^m~6?s~07]~&FK~gy~$#d~%@N~$(d~7B~",">M~cg~Sh&~"],aN ["]d~$3*~]f~%Eu~%*t~Ty~_v~$^m~6?2~08B~&Ef~g8~$##~%A4~$)I~8(~","?3~c&~-2a~RaA~"],aN ["1<b~LOi~_1n~4Xa~7MS~,*.~@.y~B6c~Su;~.7#~%P`~&Gg~t[~%xm~%q#~","'q]~$G3~(P|~&h0~*m'~Rx,~"],aN ["1=G~LPN~_2S~4W{~7Ln~,)H~@.8~B5}~CKf~I:I~%Oz~&G&~sv~%yR~%p=~","'pw~$FM~(P;~&gJ~4)M~Kpy~6zj~"],aN ["]d~$3*~]f~%Eu~%*t~Ty~_v~$^m~6?s~07]~$(`~8e~?p~fT~&L3~ce~$#h~","%7}~-1{~F'|~C?{~"]]
lemma oD:bU 48 fE 0 64=true:=by d1
lemma oC:aD 48 cU gG 4294967296 9572135731200 0 8=true:=by d1
lemma oB:aD 48 cU gG 4294967296 9572135731200 8 8=true:=by d1
lemma nE:aD 48 cU gG 4294967296 9572135731200 16 8=true:=by d1
lemma nD:aD 48 cU gG 4294967296 9572135731200 24 8=true:=by d1
lemma nC:aD 48 cU gG 4294967296 9572135731200 32 8=true:=by d1
lemma nB:aD 48 cU gG 4294967296 9572135731200 40 8=true:=by d1
lemma pk:∀ x:Fin 48->ℝ,0<=∑ a:Fin 48,∑ b:Fin 48,x a*a6 (eC cU a.val b.val)*x b :=
 bZ (S:=65536) (lcm:=9572135731200) (by d1) (fun i=>by
   by_cases h0:i.val < 8
   . x1 ar oC i.val (by o1) (by o1)
   by_cases h1:i.val < 16
   . x1 ar oB i.val (by o1) (by o1)
   by_cases h2:i.val < 24
   . x1 ar nE i.val (by o1) (by o1)
   by_cases h3:i.val < 32
   . x1 ar nD i.val (by o1) (by o1)
   by_cases h4:i.val < 40
   . x1 ar nC i.val (by o1) (by o1)
   . x1 ar nB i.val (by o1) (by o1))
def nM:=cL 0 4 (aN ["+Pl?##~6F?h##~Bq>z##~Y6iE##~pW7l##~$8l>-##~$CamU##~$_G*U##~","%$_$5##~%2-'[##~%v|`;##~(W765##~"])
def cM:=lJ nM 6 [aN ["2^~0S~0U~0W~0Y~0[~0^~*;~0b~0d~0f~*C~0j~*G~0n~0p~*M~0t~*Q~0x~","*U~0|~"],aN ["2_~0T~0V~0X~0Z~0]~0_~*<~0c~0e~0g~*D~0k~*H~0o~0q~*N~0u~*R~0y~","*V~0}~"],dN "19~h~j~+[~+^~+`~)U~+d~v~x~$`~|~$d~$%~+r~)h~+v~)l~+z~)p~,#~",dN "1:~i~k~+]~+_~+a~)V~+e~w~y~$a~}~$e~$&~+s~)i~+w~)m~+{~)q~,$~",dN "1;~j~l~n~p~$W~t~+f~+h~)^~+l~)b~+p~+r~)h~+v~)l~+z~)p~,#~",dN "1<~k~m~o~q~$X~u~+g~+i~)_~+m~)c~+q~+s~)i~+w~)m~+{~)q~,$~",dN "1=~+[~+^~+`~)U~+d~+f~+h~)^~+l~)b~+p~$'~$j~$+~$n~$/~$r~$3~",dN "1>~+]~+_~+a~)V~+e~+g~+i~)_~+m~)c~+q~$(~$k~$,~$o~$0~$s~$4~",dN "1?~+^~p~)U~+d~v~+h~$`~|~)b~+p~$'~)h~+v~$n~$/~)p~,#~",dN "1@~+_~q~)V~+e~w~+i~$a~}~)c~+q~$(~)i~+w~$o~$0~)q~,$~",dN "1A~+`~$W~t~v~+h~$`~|~)b~+p~+r~$j~$+~)l~+z~$r~$3~",dN "1B~+a~$X~u~w~+i~$a~}~)c~+q~+s~$k~$,~)m~+{~$s~$4~",dN "1C~)U~+d~+f~x~)^~+l~$d~$%~+r~$j~$+~)l~+z~$r~$3~",dN "1D~)V~+e~+g~y~)_~+m~$e~$&~+s~$k~$,~)m~+{~$s~$4~",dN "--~/;~)Y~$^~'Q~)`~&p~$f~$h~'[~)j~&z~$p~'d~)r~",dN "-.~/<~)Z~$_~'R~)a~&q~$g~$i~']~)k~&{~$q~'e~)s~",dN "1G~+f~x~)^~+l~$d~$%~$'~)h~+v~$n~$/~)p~,#~",dN "1H~+g~y~)_~+m~$e~$&~$(~)i~+w~$o~$0~)q~,$~",dN "1I~x~)^~+l~)b~+p~$'~$j~$+~)l~+z~)p~,#~",dN "1J~y~)_~+m~)c~+q~$(~$k~$,~)m~+{~)q~,$~",dN "1K~)^~+l~)b~+p~+r~)h~+v~$n~$/~$r~$3~",dN "1L~)_~+m~)c~+q~+s~)i~+w~$o~$0~$s~$4~",dN "-5~/C~&p~$f~)f~'[~)j~&z~$p~'#~$t~",dN "-6~/D~&q~$g~)g~']~)k~&{~$q~'$~$u~",dN "1O~$d~$%~+r~)h~+v~$n~$/~$r~$3~",dN "1P~$e~$&~+s~)i~+w~$o~$0~$s~$4~",dN "-9~/G~$h~&v~$l~'`~)n~'d~)r~",dN "-:~/H~$i~&w~$m~'a~)o~'e~)s~",dN "1S~$'~$j~$+~)l~+z~)p~,#~",dN "1T~$(~$k~$,~)m~+{~)q~,$~",dN "1U~)h~+v~)l~+z~$r~$3~",dN "1V~)i~+w~)m~+{~$s~$4~",dN "-?~/M~&z~$p~'d~)r~",dN "-@~/N~&{~$q~'e~)s~",dN "1Y~$n~$/~)p~,#~",dN "1Z~$o~$0~)q~,$~",dN "-C~/Q~'d~)r~",dN "-D~/R~'e~)s~",[1318,616,810],[1319,617,811],[936,1130],[937,1131],[1322],[1323]]
def eU:=gb 6 [[128,142,144,154,156,160,162,164,166,232,234],[129,143,145,155,157,161,163,165,167,233,235],[128],[129],[194,142,144,214,216,160,162,164,166,232,234],[195,143,145,215,217,161,163,165,167,233,235],[130],[131],[196,206,208,150,152,168,170],[197,207,209,151,153,169,171],[132],[133],[198,142,144,154,156,232,234],[199,143,145,155,157,233,235],[134],[135],[200,142,144,214,216,154,156,160,162,232,234],[201,143,145,215,217,155,157,161,163,233,235],[136],[137],[202,142,144,214,216,154,156,160,162,164,166,360,362],[203,143,145,215,217,155,157,161,163,165,167,361,363],[138],[139],[204,142,144,164,166,232,234],[205,143,145,165,167,233,235],[140],[141],[142],[143],[144],[145],[210,150,152,224,226,168,170],[211,151,153,225,227,169,171],[146],[147],[212,154,156,160,162,232,234],[213,155,157,161,163,233,235],[148],[149],[150],[151],[152],[153],[154],[155],[156],[157],[222,160,162,164,166,232,234],[223,161,163,165,167,233,235],[158],[159],[160],[161],[162],[163],[164],[165],[166],[167],[168],[169],[170],[171]]
def gH:=gb 6 [[2334208],[2334209],dN "$9##~$yqx~",dN "$9#$~$yqy~",dN "$9##~s?r~$fz|~",dN "$9#$~s?s~$fz}~",dN "$9##~s?r~$Iz+~}Qz~",dN "$9#$~s?s~$Iz,~}Q{~",dN "$9##~O)Y~fY#~@cp~$cpp~",dN "$9#$~O)Z~fY$~@cq~$cpq~",dN "$9##~O)Y~fY#~@cp~&4E~$cn%~",dN "$9#$~O)Z~fY$~@cq~&4F~$cn&~",dN "$9##~O)Y~fY#~@cp~$Rr;~)'n~h'7~",dN "$9#$~O)Z~fY$~@cq~$Rr<~)'o~h'8~",dN "d2^~B2C~UM[~3.K~$g9~$.P'~3LE~rlj~",dN "d2_~B2D~UM]~3.L~$g:~$.P(~3LF~rlk~",dN "$9##~O)Y~fY#~@cp~&4E~$Rzn~<yI~KgC~RvC~",dN "$9#$~O)Z~fY$~@cq~&4F~$Rzo~<yJ~KgD~RvD~",dN "$9##~s?r~,>f~@cp~i_z~h8|~=CG~+xI~2V)~$;_p~",dN "$9#$~s?s~,>g~@cq~i_{~h8}~=CH~+xJ~2V*~$;_q~",dN "$9##~s?r~,>f~@cp~kFb~iwK~6+t~+2K~,n+~$&_#~f93~",dN "$9#$~s?s~,>g~@cq~kFc~iwL~6+u~+2L~,n,~$&_$~f94~",dN "d2^~_,/~('K~3.K~VUl~UPS~3hG~4Ir~-/~d9z~@&U~q[5~",dN "d2_~_,0~('L~3.L~VUm~UPT~3hH~4Is~-0~d9{~@&V~q[6~",dN "$9##~s?r~,>f~@cp~i_z~h8|~=CG~+xI~2V)~{R3~Ll#~Kyx~PKW~",dN "$9#$~s?s~,>g~@cq~i_{~h8}~=CH~+xJ~2V*~{R4~Ll$~Kyy~PKX~",dN "d2^~_,/~('K~3.K~V]5~UVx~3Ox~?F3~,_r~hL|~2%h~A5n~&dO~gQ%~",dN "d2_~_,0~('L~3.L~V]6~UVy~3Oy~?F4~,_s~hL}~2%i~A5o~&dP~gQ&~",aN ["$9##~s?r~,>f~@cp~kFb~iwK~6+t~+2K~,n+~$([)~3.Y~4'n~8zK~IB?~","Ir|~"],aN ["$9#$~s?s~,>g~@cq~kFc~iwL~6+u~+2L~,n,~$([*~3.Z~4'o~8zL~IB@~","Ir}~"],aN ["$9##~O)Y~k^G~0WM~i_z~lpU~0m1~+2K~,n+~$&_#~D.5~/F|~6?7~+Qr~","*G[~VCU~"],aN ["$9#$~O)Z~k^H~0WN~i_{~lpV~0m2~+2L~,n,~$&_$~D.6~/F}~6?8~+Qs~","*G]~VCV~"],aN ["d2^~B2C~U`G~2S-~V]5~W]S~*?[~4Ir~-/~hlU~9X=~5J|~(nC~9{O~+T%~","(D3~hu9~"],aN ["d2_~B2D~U`H~2S.~V]6~W]T~*?]~4Is~-0~hlV~9X>~5J}~(nD~9{P~+T&~","(D4~hu:~"],aN ["$9##~O)Y~k^G~0WM~kFb~k2+~)S7~+xI~2V)~$&gS~C|G~/yh~5O;~,_;~",")?O~+bU~Cjh~IM)~"],aN ["$9#$~O)Z~k^H~0WN~kFc~k2,~)S8~+xJ~2V*~$&gT~C|H~/yi~5O<~,_<~",")?P~+bV~Cji~IM*~"],aN ["d2^~B2C~U`G~2S-~VUl~Wcx~*W+~?F3~,_r~hL|~9wr~>9r~t[~q+~12A~","&o7~9qY~*jn~`Br~"],aN ["d2_~B2D~U`H~2S.~VUm~Wcy~*W,~?F4~,_s~hL}~9ws~>9s~t]~q,~12B~","&o8~9qZ~*jo~`Bs~"],aN ["$9##~O)Y~k^G~0WM~i_z~lpU~0m1~+2K~,n+~$([)~=xG~0%1~2`G~+'v~","02%~+mx~(`x~',K~FTb~F@+~"],aN ["$9#$~O)Z~k^H~0WN~i_{~lpV~0m2~+2L~,n,~$([*~=xH~0%2~2`H~+'w~","02&~+my~(`y~',L~FTc~F@,~"],aN ["d2^~B2C~U`G~2S-~V]5~W]S~*?[~4Ir~-/~i^^~8A7~D{?~-f`~1X#~s9~","*'^~8Q#~-/%~:pS~.D#~XnS~"],aN ["d2_~B2D~U`H~2S.~V]6~W]T~*?]~4Is~-0~i^_~8A8~D{@~-fa~1X$~s:~","*'_~8Q$~-/&~:pT~.D$~XnT~"],aN ["$9##~O)Y~k^G~0WM~kFb~k2+~)S7~+xI~2V)~$(RS~>(j~/Kz~3OC~)vQ~","1;W~()1~&$=~,wS~%kI~/PG~QNv~/PK~"],aN ["$9#$~O)Z~k^H~0WN~kFc~k2,~)S8~+xJ~2V*~$(RT~>(k~/K{~3OD~)vR~","1;X~()2~&$>~,wT~%kJ~/PH~QNw~/PL~"]]
lemma oG:bU 44 eU 0 64=true:=by d1
lemma oF:aD 44 cM gH 1073741824 9572135731200 0 8=true:=by d1
lemma oE:aD 44 cM gH 1073741824 9572135731200 8 8=true:=by d1
lemma nK:aD 44 cM gH 1073741824 9572135731200 16 8=true:=by d1
lemma nJ:aD 44 cM gH 1073741824 9572135731200 24 8=true:=by d1
lemma nI:aD 44 cM gH 1073741824 9572135731200 32 8=true:=by d1
lemma nH:aD 44 cM gH 1073741824 9572135731200 40 4=true:=by d1
lemma pn:∀ x:Fin 44->ℝ,0<=∑ a:Fin 44,∑ b:Fin 44,x a*a6 (eC cM a.val b.val)*x b :=
 bZ (S:=32768) (lcm:=9572135731200) (by d1) (fun i=>by
   by_cases h0:i.val < 8
   . x1 ar oF i.val (by o1) (by o1)
   by_cases h1:i.val < 16
   . x1 ar oE i.val (by o1) (by o1)
   by_cases h2:i.val < 24
   . x1 ar nK i.val (by o1) (by o1)
   by_cases h3:i.val < 32
   . x1 ar nJ i.val (by o1) (by o1)
   by_cases h4:i.val < 40
   . x1 ar nI i.val (by o1) (by o1)
   . x1 ar nH i.val (by o1) (by o1))
def ny:=cL 0 4 (aN ["*./G##~1'Lz##~>c?7##~Puiv##~$zuWx##~%Y=>n##~&yF^[##~'=),Q##~","*EadO##~00Rv[##~:Vt#|##~Om[L1##~$eq(u=##~"])
def cy:=lJ ny 6 [dN "2^~/p~/q~/r~/w~/x~/y~/z~0$~0%~0&~0'~0,~0-~0.~0/~",[1537,962,579],[642,323],[3],dN "1;~,>~,?~.P~.Q~.R~.S~,L~,M~,N~,O~.a~.b~.c~.d~",dN "1<~,?~,D~,E~,F~,G~.X~.Y~.Z~.[~.a~.b~.c~.d~",dN "1=~.P~.Q~.R~.S~.X~.Y~.Z~.[~,T~,U~,V~,W~",dN "'B~%7~%8~%9~%>~%?~%@~%A~%F~%G~%H~%I~%N~%O~%P~%Q~",dN "'C~%8~%9~$X~$Y~$Z~$[~%F~%G~%H~%I~$i~$j~$k~$l~",dN "'D~%9~%>~%?~%@~%A~$a~$b~$c~$d~$i~$j~$k~$l~",dN "'E~$X~$Y~$Z~$[~$a~$b~$c~$d~%N~%O~%P~%Q~",dN "1B~.Q~,F~.S~,L~.Y~,N~.[~,T~.b~,V~.d~",dN "1C~.R~,G~,L~.Y~,N~.[~.a~,U~.c~,W~",dN "1D~.S~.X~,M~.Z~,O~.a~,U~.c~,W~",dN "1E~.X~,M~.Z~,O~,T~.b~,V~.d~",dN "'J~$Y~%@~$[~%F~$b~%H~$d~%N~$j~%P~$l~",dN "'K~$Z~%A~%F~$b~%H~$d~$i~%O~$k~%Q~",dN "'L~$[~$a~%G~$c~%I~$i~%O~$k~%Q~",dN "'M~$a~%G~$c~%I~%N~$j~%P~$l~",dN "1J~,M~.Z~.[~,T~,U~.c~.d~",dN "1K~.Z~.[~.a~.b~,V~,W~",dN "1L~,O~.a~.b~,V~,W~",dN "1M~,T~,U~.c~.d~",dN "'R~%G~$c~$d~%N~%O~$k~$l~",dN "'S~$c~$d~$i~$j~%P~%Q~",dN "'T~%I~$i~$j~%P~%Q~",dN "'U~%N~%O~$k~$l~",dN "1R~.b~.c~,W~",dN "1S~,V~.d~",[1309,1054],[1310],[415,160,161,226],[416,225,162],[417,162],[418]]
def de:=gb 7 [[962,1091],[128],[129],[130],[130],[130],[130],[130],[130],[131],[131],[131],[131],[131],[131],[131],[131],[130],[130],[130],[130],[130],[130],[130],[130],[131],[131],[131],[131],[131],[131],[131],[131],[130],[130],[130],[130],[130],[130],[130],[130],[131],[131],[131],[131],[131],[131],[131],[131],[130],[130],[130],[130],[130],[130],[130],[130],[131],[131],[131],[131],[131],[131],[131],[131],[132],[133],[134],[135],[136],[137],[138],[139],[140],[141],[142],[143],[144],[145],[146],[147],[148],[149],[150],[151],[152],[153],[154],[155],[156],[157],[158],[159],[160],[161],[162]]
def iJ:=gb 6 [[52929280],[98703873],dN "&eF{~4+Of~",dN "$cao~%O/-~?+g~",dN "8>CO~S15[~",dN "8>CO~6)85~O6y:~",dN "8>CO~6)85~?})i~DFJ`~",[5642247],dN "%DRq~*D&b~",dN "%DRq~&:*A~)Yh<~",dN "%DRq~&:*A~(8/y~'&$G~",dN "8>CO~+Z9p~4'be~%SJd~O/$D~",dN "8>CO~+Z9p~4'be~%SJd~|RH~O.&5~",dN "8>CO~+Z9p~4'be~%SJd~@71*~$]5/~D%lq~",dN "8>CO~+Z9p~4'be~%SJd~|RH~@9j3~&[{B~Cnhb~",dN "%DRq~$eUK~%j*N~y1M~)RvR~",dN "%DRq~$eUK~%j*N~y1M~2WN~)Rd'~",dN "%DRq~$eUK~%j*N~y1M~(KF<~?VU~&X&:~",dN "%DRq~$eUK~%j*N~y1M~2WN~(K{v~$(HV~&I[5~",dN "8>CO~6)85~$154~%SJd~3j^2~3HA/~&tfD~&O(G~H#<$~",dN "8>CO~6)85~$154~%SJd~0I'g~0.Gt~.5*:~-%a'~7m[c~AX81~",dN "8>CO~6)85~$154~%SJd~3j^2~3HA/~&tfD~&O(G~1LTH~+U/7~C{+,~",dN "8>CO~6)85~$154~%SJd~0I'g~0.Gt~.5*:~-%a'~25xN~*/hG~1o]2~@JMr~",dN "%DRq~&:*A~?}s~y1M~%l}8~%fDA~$+3L~lGn~(&zJ~",dN "%DRq~&:*A~?}s~y1M~%l|R~%fC[~$+42~lHS~&]]u~&O5?~",dN "%DRq~&:*A~?}s~y1M~%l}8~%fDA~$+3L~lGn~&4={~$wjK~&FQ,~",dN "%DRq~&:*A~?}s~y1M~%l|R~%fC[~$+42~lHS~&]]4~mK'~$Q{F~&&*d~",aN ["8>CO~+Z9p~0+W8~.62?~3j^2~0l%S~%G*Z~-%a'~7m[c~'7nC~)oi{~-x3z~",">H;c~"],aN ["8>CO~+Z9p~0+W8~.62?~0I'g~4*yj~,cJw~&O(G~7m[c~'7nC~)oi{~-x3z~","%#+_~>Ac)~"],aN ["8>CO~+Z9p~0+W8~.62?~3j^2~0l%S~%G*Z~-%a'~25xN~1nf+~/p&Z~$3ot~","%#+_~-h#`~</>*~"],aN ["8>CO~+Z9p~0+W8~.62?~0I'g~4*yj~,cJw~&O(G~25xN~1nf+~/p&Z~$3ot~","-W;.~%j;h~'6>6~;j<`~"],aN ["%DRq~$eUK~%j)i~y23~%l}8~%sj+~XFs~lHS~&]]u~$LdO~$0lq~d)b~","%qr2~"],aN ["%DRq~$eUK~%j)i~y23~%l|R~%sjl~XGX~lGn~&]]u~$LdO~$0lq~d)b~FQ*~","%oHf~"],aN ["%DRq~$eUK~%j)i~y23~%l}8~%sj+~XFs~lHS~&]]4~$Le5~$0mV~d(|~FQ*~","Kkn~%l0B~"],aN ["%DRq~$eUK~%j)i~y23~%l|R~%sjl~XGX~lGn~&]]4~$Le5~$0mV~d(|~FQk~","Kk-~RvT~%gTO~"]]
lemma oq:bU 35 de 0 96=true:=by d1
lemma op:aD 35 cy iJ 68719476736 9572135731200 0 8=true:=by d1
lemma oo:aD 35 cy iJ 68719476736 9572135731200 8 8=true:=by d1
lemma nw:aD 35 cy iJ 68719476736 9572135731200 16 8=true:=by d1
lemma nv:aD 35 cy iJ 68719476736 9572135731200 24 8=true:=by d1
lemma nu:aD 35 cy iJ 68719476736 9572135731200 32 3=true:=by d1
lemma pd:∀ x:Fin 35->ℝ,0<=∑ a:Fin 35,∑ b:Fin 35,x a*a6 (eC cy a.val b.val)*x b :=
 bZ (S:=262144) (lcm:=9572135731200) (by d1) (fun i=>by
   by_cases h0:i.val < 8
   . x1 ar op i.val (by o1) (by o1)
   by_cases h1:i.val < 16
   . x1 ar oo i.val (by o1) (by o1)
   by_cases h2:i.val < 24
   . x1 ar nw i.val (by o1) (by o1)
   by_cases h3:i.val < 32
   . x1 ar nv i.val (by o1) (by o1)
   . x1 ar nu i.val (by o1) (by o1))
def nr:=cL 0 4 (aN ["*vDj##~&Xf0Q##~'-njO##~)irQW##~**36-##~4x7&U##~@+VUS##~","FjRcA##~FzCKt##~M^?Xb##~"])
def eT:=lJ nr 4 [[128,334],[129,326],dN ".G~*r~*2~*~,~-~",dN "/o~*5~*y~'G~(.~'J~",dN "/p~,>~*u~*w~*7~",dN "/q~*4~*6~*x~",[518],[1031,9,10],dN ".M~-k~*9~*{~*}~",[1033,970],[1034],dN ".P~*z~*:~*<~",[1164,461,399],[1165,783],[526],[1167]]
def f2:=gb 6 [[134],[142],[128],[129],[198],[206],[206],[198],[134],[130,197,135,201,202],[194,196,199,137,138],[134],[134],[130,132,202],[194,133,138],[134],[195,203,204,205,143],[194,196,133,199,138],[130,132,197,135,201,330],[131,200,140,141,207],[195,136,143],[194,137,138],[130],[131,139,207],[131,200,139,140,207],[206],[142],[131,200,139,140,141,335],[131,141,207],[206],[142],[131],[198],[206],[206],[198],[198],[206],[206],[198],[134],[132,135,202],[133,199,138],[134],[134],[132],[133],[134],[136,204,143],[199,137,138],[135],[139,140,207],[136],[137],[138],[139],[140,141,207],[206],[142],[140],[141],[206],[142],[143]]
def oa:=gb 4 [[28928],[28929],[92546],[100739],[46274,89476],dN "(cK~)[`~+pP~",[33985,22662],dN "%r~(sn~%xX~,@4~",[42499,82184],dN "%r~(sn~%xX~'[*~+,c~",dN "%r~(uz~%ze~'bN~+#L~k7~",dN "(9w~-.%~l_~",dN "${m~(GO~7g~.%p~",dN "$|R~(H5~7&~in~.#$~",[33984,22670],dN "${m~*K`~>0~(Rv~(v(~(JH~"]
lemma oj:bU 16 f2 0 64=true:=by d1
lemma oi:aD 16 eT oa 262144 9572135731200 0 8=true:=by d1
lemma oh:aD 16 eT oa 262144 9572135731200 8 8=true:=by d1
lemma o9:∀ x:Fin 16->ℝ,0<=∑ a:Fin 16,∑ b:Fin 16,x a*a6 (eC eT a.val b.val)*x b :=
 bZ (S:=512) (lcm:=9572135731200) (by d1) (fun i=>by
   by_cases h0:i.val < 8
   . x1 ar oi i.val (by o1) (by o1)
   . x1 ar oh i.val (by o1) (by o1))
def nt:=cL 0 3 (dN "'gI;##~(0&z##~-acY##~2&Q3##~$r4{j##~")
def fD:=lJ nt 4 [dN "(b~&W~&Y~&[~&^~&`~&b~",dN "(c~&X~&Z~&]~&_~&a~&c~",dN "'=~$M~j~$Q~n~$U~",dN "'>~$N~k~$R~o~$V~",dN "'?~j~$Q~n~p~",dN "'@~k~$R~o~q~",[390,72,138,140],[391,73,139,141],[392,74,140],[393,75,141],[394,140],[395,141],[396],[397]]
def gF:=gb 6 [[],[],[128],[129],[],[],[130,196,136,138,204],[131,197,137,139,205],[],[],[194,132,140],[195,133,141],[],[],[130,134,204],[131,135,205],[],[],[130,196,134,136,204],[131,197,135,137,205],[],[],[130,196,134,136,138,332],[131,197,135,137,139,333],[],[],[130,138,204],[131,139,205],[],[],[130],[131],[],[],[132,200,140],[133,201,141],[],[],[134,136,204],[135,137,205],[],[],[132],[133],[],[],[134],[135],[],[],[136,138,204],[137,139,205],[],[],[136],[137],[],[],[138],[139],[],[],[140],[141]]
def ob:=gb 4 [[84352],[84353],[5440,24194],[5441,24195],dN "`K~zj~%n[~",dN "`L~zk~%n]~",dN "`K~$2|~p/~%[1~",dN "`L~$2}~p0~%[2~",dN "`K~zj~b[~ax~%_%~",dN "`L~zk~b]~ay~%_&~",dN "`K~$2|~p/~>+~Yp~%R`~",dN "`L~$2}~p0~>,~Yq~%Ra~",dN "`K~zj~$VU~$%Q~$G`~$<?~x'~",dN "`L~zk~$VV~$%R~$Ga~$<@~x(~"]
lemma on:bU 14 gF 0 64=true:=by d1
lemma om:aD 14 fD ob 4194304 9572135731200 0 8=true:=by d1
lemma ol:aD 14 fD ob 4194304 9572135731200 8 6=true:=by d1
lemma pb:∀ x:Fin 14->ℝ,0<=∑ a:Fin 14,∑ b:Fin 14,x a*a6 (eC fD a.val b.val)*x b :=
 bZ (S:=2048) (lcm:=9572135731200) (by d1) (fun i=>by
   by_cases h0:i.val < 8
   . x1 ar om i.val (by o1) (by o1)
   . x1 ar ol i.val (by o1) (by o1))
def hQ:=bv [(0,aN ["$~&~(~B~5Pi~VFH~VGo~5U&~5VL~s~%>~$)2~(0~$,$~*}~$.q~-o~<y~>D~",":,~;R~B]~D(~?k~A6~$=*~<(~$?w~>u~$Bi~Ag~$EZ~DX~:)k~:+6~5}q~","6$<~:$,~:%R~6(T~6){~$So~Rm~$Va~U_~$YR~XP~$]D~[B~kL~ls~hZ~j&~","q0~rV~n>~oe~$kX~jV~$nJ~mH~$q<~p:~$t.~s,~V~VF]~5U:~=2~:@~Bq~","@$~:*$~6#*~:$@~6(i~ka~ho~qD~nR~"]),(1,aN ["(~*~4~5PZ~VF:~VGa~5Ts~5V>~@~$g~$(Z~'X~$+L~*J~$.>~-<~<k~>6~","9y~;D~BN~Cu~?]~A(~$<R~;P~$?D~>B~$B6~A4~$E(~D&~:)]~:+(~5}c~","6$.~:#y~:%D~6(F~6)m~$S<~R:~$V.~U,~$X{~Wy~$[m~Zk~k>~le~hL~is~","p}~rH~n0~oV~$k&~j$~$ms~lq~$pe~oc~$sV~rT~6~VF<~5Tu~<m~9{~BP~","?_~:)_~5}e~:#{~6(H~k@~hN~q$~n2~"]),(2,aN [",~.~5PT~VF4~VGZ~5Tm~5V8~2~$X~$(L~'J~$+>~*<~$.0~-.~<e~>0~9s~",";>~BH~Co~?V~@}~$<D~;B~$?6~>4~$B(~A&~$Du~Cs~:)V~:*}~5}]~6$(~",":#s~:%>~6(@~6)g~$S.~R,~$U{~Ty~$Xm~Wk~$[_~Z]~k8~l_~hF~im~pw~","rB~n*~oP~$js~iq~$me~lc~$pV~oT~$sH~rF~0~VF6~5To~<g~9u~BJ~?X~",":)X~5}_~:#u~6(B~k:~hH~py~n,~"]),(3,aN ["D~H~J~G}q~H$<~H%c~N~$u~$(i~'g~$+Z~*X~$.L~-J~P~%)m~&B~'i~%.*~","%/P~,&~-L~T~${~&F~$'H~$+a~*_~,*~$-,~V]~X(~YN~Zu~Py~RD~Sk~U6~","$SJ~RH~$V<~U:~$Y.~X,~$[{~Zy~%Uu~%W@~Sq~U<~%[X~%^$~YT~Z{~$SP~","RN~Su~$Tw~$Y4~X2~YX~$ZZ~F~L~H$>~R~&D~%.,~,(~V_~YP~P{~Sm~%Uw~","Ss~%[Z~YV~"])]
def ev:=fU ["Q'n?+bG~$)@1vnF5~%mXsl'+#~%*?LYVr#~Qs8_9##~$J<LcA#$~","%57QZ:f#~r8J)d##~%u9Sn|#$~(/-K5fG#~~~~~%ksCsU##~vmY/-/$~","$D$P=<Y~(rf(?IH~%,Z@6`G~*/-{La6~+;|_|Kl~${>5[#$~+`qv5Kl~","/']%W$Z~${>5[#$~)9#o@r$~~~~~~~~~~~~~~$bct}YLZ~~~~~~~~"]
lemma nb:aJ 47 (aw bD 3 47 96 cD bR bL aF hQ) ev=true:=by d1
def hO:=bv [(4,aN ["5Pk~5Pq~5cn6<~5e:`.~5dSxc~R`No~$]zm~5P{~w8F~UTFR~'QrP~Tn`,~","&l0*~$'Hf8~5Pw~$]zi~%Cb4~$*=]w~$)VvP~'QrL~(8Xs~SF64~%Cb2~","w8@~5Pu~V;-s~(8Xq~&l0$~Tn`&~=+a(~=mGN~?9q@~>S.u~:6iD~:xOk~","<Dy]~;_76~jagB~;_7@~i{$w~:xOu~mU_&~>S/$~lowZ~=mGX~$>I}g~","$=d;@~;_7<~<Dyc~$A>uJ~$@X3$~>S.{~?9qF~kGMc~<Dya~:xOo~i{$q~","n<EF~?9qD~=mGR~lowT~5Pm~5Ps~5e:`0~$'Hf:~$]zk~$*=]y~'QrN~","=+a*~?9qB~:6iF~<Dy_~$>I}i~;_7>~$A>uL~>S.}~"]),(5,aN ["VFJ~VFN~5dunB~5e[Ti~VFT~$=-{~U4Ta~'2%_~Sh+o~%eVm~V]#R~(YNP~",">u$T~?Zf{~<%,q~<fo<~=LUc~>3=.~:W_$~;>EJ~kiCB~<fo@~n^;&~?Zg$~","j@uP~;>EN~m5m4~>3=2~$)xl0~$*_RV~VFV~$'jZs~'sh,~(YNR~%#pH~","%eVo~U4Tg~'2%e~VFZ~$=.&~'sh0~Uv<2~%#pL~S&DN~>u$Z~?Zg&~<%,w~","<foB~$@z(_~$A`k*~$>*0{~$>ksF~>u$_~mwSa~<%,{~k'[}~m5m:~>3=8~","j@uV~;>ET~VFR~VFL~5dunD~>u$V~<%,s~=LUe~:W_&~$)xl2~VFX~'sh.~","%#pJ~>u$]~<%,y~$@z(a~$>*0}~"]),(6,aN ["VGq~5duoi~5e[V4~>3>_~m5na~j@v}~;>F{~>u&*~mwU,~k'^H~<%.F~",">u%{~?ZhF~<fpc~<%.<~>3>T~=LW.~:W`J~;>Fq~Uv=X~'siV~%#qs~S&Eu~","U4V2~'2'0~$=/L~VH&~$*_S}~$)xmV~VG}~$'j]>~'siR~(YOy~%eX:~","%#qo~j@vw~;>Fu~>3>X~m5nZ~<fpg~kiDi~n^<L~?ZhJ~?ZhL~>u&&~<%.B~","<fpi~$@z**~$A`lP~$>ktm~$>*2F~Sh-:~%eX8~(YOw~V]$y~$=/F~VG{~","U4V,~'2'*~5d4-D~VGs~5duok~>u%}~<fpe~>3>V~:W`L~$*_T$~VH$~","'siT~%eX<~?ZhN~<%.D~$@z*,~$>kto~"]),(7,aN ["5U(~5U,~5U2~w<X~V;20~(8^.~Tnd>~&l4<~SF:L~%CfJ~$)Vzi~$*=b4~","$^$&~%CfL~5U4~$'HjP~'Qve~(8^0~TndD~&l4B~$^$*~R`S,~5U8~w<_~","'Qvi~UTJk~>S38~?9u_~$=d?X~$>J'$~;_;T~<D}{~$@X7<~$A>yc~>S3<~","mUc>~i{)4~:xT2~;_;X~jakZ~lo{s~=mKq~>S32~?9uX~:6m]~:xT(~;_;N~","<D}u~=+e@~=mKg~kGQ{~<D}y~lo{m~=mKk~n<I_~?9u]~i{).~:xT,~","5dS|}~5U0~5U*~$)Vzk~$^$(~5U6~'Qvg~>S3:~$=d?Z~;_;V~$@X7>~",">S34~:6m_~;_;P~=+eB~"])]
def eu:=fU ["~~~~~~~~~~~~~~~~(M)$2/G~:Ox8:cZ~'67^JAl~:jGVSx$~D,x_wm5~","*s5nO#$~EcL^mm5~S5S-?)H~*s5nO#$~~~~~~~~~~~~~~~~~~~~~~~"]
lemma na:aJ 47 (aw bD 3 47 96 cD bR bL aF hO) eu=true:=by d1
def hL:=bv [(8,aN ["5VN~UTL6~'Qx4~5V_~w>*~R`TR~$^%P~Tnek~&l5i~$*=cZ~$)V|4~$^%L~","%Cgs~$'Hkw~5VZ~'Qx0~(8_V~SF;s~%Cgq~&l5c~Tnee~V;3V~(8_T~w>$~","5VX~?9w*~>S4_~$=dA$~$>J(J~<E$F~;_<{~$@X8c~$A>{.~i{*T~:xUR~","?9w(~n<K*~lo}8~=mM6~<E$D~kGSF~>S4X~?9w$~:xUN~:6o(~;_<u~<E$@~","=mM2~=+fg~=mM<~lo}>~;_=$~jam&~:xUX~i{*Z~>S4c~mUde~5e:eo~5VV~","5VP~$*=c]~$^%N~$'Hky~'Qx2~?9w,~$=dA&~<E$H~$@X8e~>S4Z~:xUP~",";_<w~=mM4~"]),(9,aN ["u~w~y~{~VG$~VG&~5U]~5U_~=*~g(&~:8~$<g~Bi~k1m~?w~(FR~=T~=V~",":c~:e~C8~C:~@F~@H~:)w~=q}&~5}}~jb9q~:$8~:}$_~6(a~mV78~:*F~",":*H~6#L~6#N~:$c~:$e~6)0~6)2~kX~$,w:~hg~E0{~q<~$1&&~nJ~I:g~","l(~l*~i6~i8~qg~qi~nu~nw~Z~VFa~5U>~=6~:D~Bu~@(~:*(~6#.~:$D~","6(m~ke~hs~qH~nV~"]),(10,aN ["%@~%F~%D~GSz_~GSz]~04CN~04CL~$>,~%@Z~$;:~;e~$Ck~)JF~$@y~j-y~","57k~57i~35g~35e~9;s~9;q~79o~79m~{lB~ltQ(~weH~;_eo~{f_~j$Sa~","wk,~>Sc6~3GYo~3GYm~0Pa,~0Pa*~3CUg~3CUe~0Te4~0Te2~$lZ~F4o~","$ii~$+sF~$r>~J>Z~$oL~$/}2~UXP~UXN~SVL~SVJ~Y]X~Y]V~WZT~WZR~","%&~GSz>~04C.~57J~35F~9;R~79N~3GYN~0P`g~3CUF~0Tdo~UX0~SV,~","Y]8~WZ4~"]),(11,aN ["$)4~$)6~,EALw~,EALy~<|l}>~<|l}@~=0~h(}~%<B~h&0~j/D~h.a~)F.~","h+o~/z0q~/z0o~.Qc$~.Qb}~2o(T~2o(R~1FYc~1FYa~j$Ws~Ts9T~kGzk~","6$N~ltIs~Ts3q~n<x2~6*2~,YMmg~,YMmi~.`%Ca~.`%Cc~,]BeJ~,]BeL~",".]0K}~.]0L$~$+tm~hVP~F0V~hS_~$0#X~h]4~J:B~hYB~F{HD~F{HB~","ERzR~ERzP~Ip@(~Ip@&~HGr6~HGr4~$(u~<|l|{~,EALX~.Qb_~/z0P~","1FYB~2o(4~.`%CB~,YMmH~.]0K_~,]Be,~ERz2~F{H$~HGqq~Ip?c~"]),(12,aN ["(2~04F@~04F>~GS}P~GS}N~$>2~&AV~g#i~&>e~(Gy~&G:~k-T~&DH~5:Z~","5:]~38V~38X~9>c~9>e~7<_~7<a~:}(q~&peR~<EJi~wfu~=quq~&p_o~","?:H0~wlX~0Pcy~0Pcw~3G]a~3G]_~0Th&~0Th$~3CXX~3CXV~E2F~&p*~","$,r}~&m8~I<2~&ui~$0|i~&rw~U[@~U[B~SY<~SY>~Y`H~Y`J~W^D~W^F~","'s~GS}0~04E{~388~5:<~7<@~9>D~3G]@~0PcX~3CX8~0Tga~SXy~UZ}~","W^&~Y`*~"])]
def et:=fU ["~~~~~~~~~~~~~~~~$D$P=<Y~(rf(?IH~~'h*?>jm~+;|_|Kl~*s5nO#$~","+`qv5Kl~/']%W$Z~*s5nO#$~~~z$0'`##~~~~~~~~~~~~~$jD?`/l~","$S<6d8Y~S<KVJ*Y~RyH$^##~~~~"]
lemma m9:aJ 47 (aw bD 3 47 96 cD bR bL aF hL) et=true:=by d1
def hK:=bv [(13,aN ["$,&~$,(~$,*~$,,~j)Z~k,.~j&i~(@o~j/>~g-e~j,L~$BJ~2o+D~2o+F~","1F]R~1F]T~/z3a~/z3c~.Qeo~.Qeq~j$Wy~Ts9N~>S[,~To2T~ltIy~Ts3k~",";_j,~To88~.`%FT~.`%FR~,YMpZ~,YMpX~.]0Nq~.]0No~,]Bh>~,]Bh<~","J7P~jXT~$/v(~jUc~F9,~j_8~$+w_~j[F~F{K6~F{K4~ER}D~ER}B~IpBu~","IpBs~HGu(~HGu&~$+g~<|m$m~,EAOJ~/z3B~.QeP~2o+&~1F]4~.]0NP~",",]Bgy~.`%F4~,YMp:~IpBT~HGtc~F{Jq~ER}$~"]),(14,aN ["+$~+*~+(~(B4~)Dc~(?B~j(:~(Gs~%F>~(E&~AH~9AV~9AT~7?R~7?P~5=N~","5=L~3;J~3;H~:}(w~&peL~mV0.~&l^R~=quw~&p_i~jb>.~&ld6~3G`P~","3G`R~0Pfi~0Pfk~3C[H~3C[J~0Tjq~0Tjs~$0yw~(r.~I3]~(o<~$,{R~","(wm~E58~(t{~U_2~U_4~S].~S]0~Yc:~Yc<~Wa6~Wa8~*e~GT$}~04Hm~","5=.~3;*~9A6~7?2~3C[*~0TjR~3G`2~0PfJ~Ybw~W`s~U^o~S[k~"]),(15,aN ["$.s~$.u~j)a~l-*~)@J~l*8~Bo~l2i~%B&~l/w~/z6T~/z6R~.Qhc~.Qha~","2o.8~2o.6~1F`F~1F`D~:)}~=q|{~To14~?:Cs~:$>~:}$X~To6s~<EQs~",".`%IF~.`%ID~,YMsL~,YMsJ~.]0Qc~.]0Qa~,]Bk0~,]Bk.~lY2~I7u~lV@~","$0xP~l_q~E9P~l]$~$,z,~HGws~HGwu~IpEe~IpEg~ES%4~ES%6~F{N&~","F{N(~$.X~<|m'_~,EAR<~1F`&~2o-s~.QhB~/z64~,]Bjk~.]0QB~,YMs,~",".`%I&~F{Mc~ES$q~IpEF~HGwT~"]),(16,aN ["-q~(B:~*E_~k'q~*Bm~$Cq~*KB~g)L~*HP~5@>~5@@~3>:~3><~9DF~9DH~","7BB~7BD~{lH~ltP}~&l]2~n<su~{fe~j$SZ~&lbq~kH&u~3GcB~3GcD~","0PiZ~0Pi]~3C_:~3C_<~0Tmc~0Tme~*rg~$/z@~*ou~J6*~*xJ~$+{w~*uX~","F7a~Wd*~Wd(~Yf.~Yf,~S_}~S_{~Ub&~Ub$~-V~GT'o~04K_~7B$~9D(~","3=w~5?{~0TmD~3C^w~0Pi<~3Gc$~Uaa~S_]~Yei~Wce~"]),(17,aN ["<{~=$~%?0~&@2~=?t*~=@u,~)C8~*D:~h'V~&@0~%?4~g&Z~l+_~*D8~)C<~","k*c~Gbo~Hcq~$n.c~$o/e~C^g~D_i~$r2k~$s3m~$+F8~D_m~$+F>~D_s~","$/J@~Hcu~$/JF~Hc{~Ids~Jeu~E`q~Fas~E`k~Fam~Idy~Je{~$-H<~Faq~","E`u~$,G@~$1LD~Jey~Id}~$0KH~=.~=(~$Pm,~<}~%?2~=?t,~)C:~Gbq~","$n.e~C^i~$r2m~Idu~E`s~E`m~Id{~"])]
def es:=fU ["~~~~~~~~~~~~~~~~$D$P=<Y~(rf(?IH~%,Z@6`G~(y,/sf$~+;|_|Kl~","*EsRA#$~)P^J0oY~/']%W$Z~*EsRA#$~~~z$0'`##~~~~~~~~~~~~~","$jD?`/l~$S<6d8Y~L[*&}U#~LA3FU##~~~~"]
lemma m8:aJ 47 (aw bD 3 47 96 cD bR bL aF hK) es=true:=by d1
def hJ:=bv [(18,aN [">F~%@V~&AX~=@vR~=?uP~)D_~*Ea~>V~$?X~$?R~>P~j+,~(Ca~(CZ~j+&~","Gd:~He<~$o10~$n0.~C`2~Da4~$s58~$r46~$,Hg~Eb@~$-Ic~Fc<~$0Lo~","IfH~$1Mk~JgD~Jg@~If>~Eb<~Fc>~Fc8~Eb6~IfD~JgF~$+Ge~Da>~Da8~","$+G_~$/Km~HeF~He@~$/Kg~$MkL~>N~$QoT~>H~%@X~=@vT~)Da~Gd<~","$o12~C`4~$s5:~JgB~Eb>~Fc:~IfF~"]),(19,aN [":.~:2~$Pj8~$Qk:~=?q8~=@r:~:>~$;@~h$e~&=>~j&o~(?H~l(m~*AF~","G_}~Ha$~E^$~F_&~CZu~D[w~Ib,~Jc.~$+CF~D[{~E^(~$,DN~$/GN~Ha(~","Ib0~$0HV~$n+q~$o,s~Ib&~Jc(~$r/y~$s0{~E]y~F^{~$+CL~D]&~$-EJ~","F_$~$/GT~Ha.~$1IR~Jc,~%<@~:6~)@H~:<~:0~$Pj:~=?q:~G`$~E^&~","CZw~Ib.~$n+s~Ib(~$r/{~E]{~"]),(20,aN [";T~$Pk_~$Qla~=@sa~=?r_~$<a~;_~%=i~g%4~(@i~j(4~)Aq~k)<~GaH~","HbJ~F`L~E_J~C]@~D^B~JdT~IcR~D^L~$+Ds~$-Fq~F`J~HbT~$/H{~$1Jy~","JdR~$n-<~$o.>~JdN~IcL~$r1D~$s2F~F`F~E_D~D^F~$+Dm~E_N~$,Eu~","HbN~$/Hu~IcV~$0I}~&>i~;]~*Bq~;c~;V~$Pka~=@sc~GaJ~F`N~C]B~","JdV~$n->~JdP~$r1F~F`H~"]),(21,aN ["B_~Bc~)Hw~*Iy~l1B~*Iw~%Ds~g,>~h-:~&Eo~)H{~k0F~Ij]~Jk_~IjV~","JkX~EfT~FgV~EfN~FgP~Ija~$0Q,~$-M{~FgT~EfX~$,M$~$1R(~Jk]~","$n4F~$o5H~CdJ~DeL~$r8N~$s9P~GhR~HiT~$+K}~DeV~$/P$~HiX~$/P*~","Hi_~$+Kw~DeP~$Prk~Bg~Bm~=?yk~%Dq~Ba~)Hy~Ij_~IjX~EfV~EfP~","$n4H~CdL~$r8P~GhT~"]),(22,aN ["D*~)JB~*KD~D:~$E<~(I>~j0e~j0k~(ID~$E6~D4~Jm*~Il(~Ik}~Jm$~","Fh}~Eg{~Egu~Fhw~$+MB~Dfw~Hk*~$/QP~$/QJ~Hk$~Df}~$+MH~$n5m~","$o6o~Dfs~Ceq~$r9u~$s:w~Hj{~Giy~Jm(~$1SN~Eh$~$,NJ~Fh{~$-OF~","Il,~$0RR~$Qu8~D2~$Mq0~=@|8~%F<~D,~)JD~Jm,~Il$~Fi$~Egw~$n5o~","Dfu~$r9w~Hj}~"])]
def er:=fU ["~~~~~~~~~~~~~~~~)o*QLI#~@D`=W/$~'67^JAl~>BM(;iZ~LEw@v;#~","*EsRA#$~?4m6_{Y~`:2/t+$~*EsRA#$~~~~~~~~~~~~~~~~~~~~~~~"]
lemma m7:aJ 47 (aw bD 3 47 96 cD bR bL aF hJ) er=true:=by d1
def hI:=bv [(23,aN ["?m~?q~?}~$A$~l.P~*G*~j,R~(E,~h*H~&B}~$r5]~$s6_~Ige~Jhg~$n1T~","$o2V~Ec]~Fd_~$/M8~Hfm~$-K.~Fdc~$+I0~Dbe~$1O6~Jhk~CaX~DbZ~","Ecc~Fde~Gea~Hfc~Igk~Jhm~$/M2~Hfg~Ecg~$,J2~$+I*~Db_~Igo~$0N:~",")F,~?u~%B$~?{~=?vy~$Poy~?o~$r5_~Igg~$n1V~Ec_~CaZ~Ece~Gec~","Igm~"]),(24,aN ["A8~(FL~j-s~%CL~g*s~$BD~AB~)GT~k.{~$s8*~$r7(~Ii0~Jj2~$o3}~","$n2{~Ee(~Ff*~$+JP~Dd*~$0Oa~Ii:~$/NX~Hh2~$,KX~Ee2~Dd&~Cc$~","Ee.~Ff0~Hh.~Gg,~Ii6~Jj8~$+JV~Dd0~Jj6~$1P]~$/N_~Hh8~Ff.~$-LT~","*HT~A@~&DL~AF~=@yF~$PqD~A:~$s8,~Ii2~$o4$~Ee*~Dd(~Ee0~Hh0~","Ii8~"]),(25,aN ["$=,~$=.~.Qvw~.Qvu~<|m66~<|m68~1FnZ~1FnX~V?au~jf@k~i{Q$~SFdc~","V?[6~mZ2k~lpNF~SFjF~F{]:~F{]<~,YN&a~,YN&_~IpSy~IpS{~,]ByD~",",]ByB~$-vk~m*~hm~E0u~$2%V~ri~nP~I:a~.`%WX~.`%WZ~ES3J~ES3H~",".]0`u~.]0`w~HH+.~HH+,~.QvV~<|m5s~1Fn:~/zDH~$<m~2o<,~,EAaP~",".`%W:~ES3*~.]0`V~HH*i~F{[w~,YN&@~IpSZ~,]By$~"]),(26,aN ["<*~3LN~3LP~GT6H~GT6F~7PV~7PX~(=1s~;cli~:x|}~%D4a~(=,4~>W^i~","=mzD~%D:D~Up:~Up8~0Pwo~0Pwq~YtB~Yt@~0T{w~0T{y~G4D~$n,~$io~","$+s@~K>0~$sk~$oR~$/},~3GqX~3GqV~Sn4~Sn6~3CmP~3CmN~Wr<~Wr>~","3L0~GT6(~7P8~5N4~;k~9R<~04Ys~3Gq8~Smq~3Cm0~Wqy~Uou~0PwP~Ys}~","0T{X~"]),(27,aN ["$?y~$?{~2o?>~2o?<~<|m9(~<|m9*~n@yH~$bT:~$^Ku~:y#B~kK|&~$bNV~","$^QX~=m{e~ES6:~ES6<~,YN)R~,YN)P~HH-y~HH-{~,]B|6~,]B|4~%mc~","E3g~$-sy~%l<~%sF~I=R~$1}e~%q{~F{`.~F{`,~.`%ZJ~.`%ZL~IpVm~","IpVk~.]0cg~.]0ci~/zG:~<|m8e~2o>y~$?_~.QyH~,EAdB~1Fq,~.`%Z,~","F{_i~.]0cH~IpVL~,YN)2~ES5w~,]B{q~HH-Z~"]),(28,aN [">w~9UL~9UN~GT9:~GT98~?>IF~Re)<~R`{w~i{RD~<IL$~Re#X~Ra&Z~","lpOg~Sq(~Sq&~0Pza~0Pzc~Wu0~Wu.~0U#i~0U#k~gT.~$+v2~G1R~gRc~","gYm~$0$y~K;>~gXF~Us*~Us,~3GtJ~3GtH~Yw2~Yw4~3CpB~3Cp@~5Q&~","GT8u~9U.~>]~3N}~04]e~7S*~3Gt*~Urg~3Co}~Yvo~0PzB~Spc~0U#J~","Wtk~"])]
def ep:=fU ["~~~~~~~~~~~~~~~~%f&#WV5~.gM-[pm~%,Z@6`G~,Q1[ZVZ~3T{@zuY~",")tU73#$~+`qv5Kl~;,;(1&6~)tU73#$~~~z$0'`##~~~~~~~~~~~~~","$jD?`/l~$S<6d8Y~EzcQU%G~EdyiM##~~~~"]
lemma m6:aJ 47 (aw bD 3 47 96 cD bR bL aF hI) ep=true:=by d1
def hG:=bv [(29,aN ["$Bk~$Bm~1Ft>~1Ft<~>Wc&~SJk]~V;Y{~=mv,~;ce_~SJey~V;`_~:y),~",".`%^>~.`%^<~HH0k~HH0m~.]0fZ~.]0fX~ES9,~ES9.~jW4~K9s~$/u}~","jUi~j]s~G;N~$+wX~j[L~F{b{~F{by~,]C$&~,]C$(~IpY_~IpY]~,YN,B~",",YN,D~1Fsy~<|m;V~.Q|:~/zJ,~,EAg4~2oAk~$BP~IpY>~,YN,$~F{bZ~",",]C#c~.]0f:~ES8i~.`%]y~HH0L~"]),(30,aN ["Ai~7V:~7V<~mZ7(~%H;Z~(9*y~lpJ.~jf9a~%H5w~(90]~i{X.~3Gw:~","3Gw<~Ww}~Ww{~3Cs2~3Cs4~Ssu~Sss~(pi~$1|>~I3V~(oB~(vL~$-}u~","E52~(u&~Uuw~Uuy~0U&]~0U&Z~Yz$~Yz&~0P}T~0P}R~7Uw~GT;g~3Qo~","5Ss~04`V~9W{~AN~Yya~0P}4~UuX~0U&<~3Cro~SsT~3Gvw~Ww]~"]),(31,aN ["$E]~$E_~'VJR~<IS.~lpH]~'RE$~'VDo~?>E.~i{V]~'RJc~.`%a0~.`%a.~","Ip]N~Ip]P~.]0iL~.]0iJ~F{ek~F{em~$/xo~)s6~)ny~K7&~$+zJ~)xu~",")t]~G8]~,]C&s~,]C&u~ES;{~ES;y~,YN/4~,YN/6~HH3_~HH3]~2oD]~","<|m>H~/zLy~,EAj&~.R$,~$EB~1Fvk~HH3>~,YN.q~ES;Z~,]C&T~F{eL~",".]0i,~Ip]0~.`%`k~"]),(32,aN ["DZ~UXzT~kL(0~=mtZ~UTu&~UXtq~n@u0~:y'Z~UTze~3Gz,~3Gz.~Y|s~","Y|q~3Cv$~3Cv&~Uxk~Uxi~I6H~kY]~kUD~$1yL~E8$~k`@~k[(~$-{(~","0U)N~0U)L~Sve~Svg~0Q%F~0Q%D~Wzm~Wzo~9Zm~GT>X~5Ve~04cH~3Ta~","D@~7Xi~WzN~0Q%&~SvF~0U).~UxJ~3Cua~Y|R~3Gyi~"]),(33,aN [":)m~:)q~>Wbw~?>IB~;ck>~<IQe~$bRk~%H:6~SJj6~%H:4~kL&e~<IQc~",";ckB~jf?D~$bRo~Re'q~:)s~5crj>~:;AF~:}(m~$@]g&~$ACML~$)[NR~","$*B5y~Ts8(~&pd&~ltOV~=q{T~ltO]~=q{Z~Ts8.~&pd,~=09,~$=hoD~",":){~5dXPg~;ck:~>Wc$~'VJP~:)o~>Wby~;ck@~$bRm~:)u~:;AH~$@]g(~","$)[NT~"]),(34,aN [":+8~>WdB~?>Ji~;cle~<IS0~%H;]~$bT6~>WdL~mZ8N~UX{{~'VKy~(=3>~","V?c@~n@zo~?>Jm~5crke~:+>~:;Bm~:}*8~$@]hL~$ACNs~$*B7D~$)[Oy~","j$YD~:}*B~{mo~:+H~{mi~:+B~j$Y>~:}*<~=q|y~$>NW6~:+F~5dXR2~","<IS,~?>Jq~'VKw~:+:~>WdD~;clg~%H;_~5crkg~:;Bo~$@]hN~$*B7F~"]),(35,aN ["5}s~5}w~'RCT~(9*{~$@X`,~$A?FR~i{Py~:x|w~SFc<~%D3:~'RCX~UTsZ~","lpHc~=mta~6#$~$'I7@~;_dD~<EJk~;_d>~<EJe~5}y~5cncD~6#(~weN~",";_dH~jb8J~n<rN~?:BL~To1.~&l],~>S[$~>S[*~$)WGZ~$=dhJ~$^Ks~","5dTIm~:7:N~=,22~5}u~'RCV~$@X`.~6#&~;_dF~;_d@~5}{~"])]
def eo:=fU ["~~~~~~~~~~~~~~~~','Prpl~4[52y<6~'67^JAl~,Q1[ZVZ~;ny}yCG~",")tU73#$~0$=r>a5~G0u*f'm~)tU73#$~~~z$0'`##~~~~~~~~~~~~~","$jD?`/l~$S<6d8Y~?>@}-Ol~?,e0E##~~~~"]
lemma m5:aJ 47 (aw bD 3 47 96 cD bR bL aF hG) eo=true:=by d1
def hF:=bv [(36,aN ["6$>~(9,F~'RD{~$@XaR~$A?Gy~R`}B~$^M@~i{RJ~:y#H~lpJ(~=mv&~","(9,D~V;[F~$'I8g~6$J~;_ek~<EL6~;_ee~<EL0~5cndk~6$D~kG|6~<EL4~","wfo~6$H~&l^X~To2Z~>S]R~mV1T~?:Cq~?:Cw~$)WI&~$>JP<~$^M>~","5dTK8~:y#@~=,3X~6$@~(9,H~$@XaT~$'I8i~;_em~;_eg~5cndm~"]),(37,aN [":$.~:$2~;ceT~<IK{~>W]B~mZ1D~$bM0~Rd}2~SJdR~%H4P~n@se~?>Cc~","$=hi_~$>NP*~$)[Ho~$*B0:~:$4~5crdZ~=03F~=qum~j$R:~:}#8~Ts2J~","&p^H~Ts2D~&p^B~j$R4~:}#2~:;;e~$@]aD~:$<~5dXK(~>W]:~;ce]~","'VDm~>W]@~$bM.~:$0~;ceV~$=hia~$)[Hq~:$6~=03H~"]),(38,aN [":%T~;cf{~<IMF~(=-Z~V?]]~kK}L~<IMJ~;cg*~jf;,~UXv<~'VF:~$=hk*~","$>NQP~$*B1a~$)[J:~5crf&~:%Z~=04m~=qw8~{h*~:%_~ltK>~=qw<~","ltKD~=qwB~{h0~:%e~:}$V~$ACI6~:%c~5dXLN~?>E,~<IMN~'VF8~>W^g~","%H5{~:%V~;cf}~$=hk,~$*B1c~5crf(~=04o~"]),(39,aN ["6(V~6(Z~'RI<~UTy>~i{Vc~:y'a~lpN@~=mz>~SFh{~%D8y~>Saa~?:H,~","6(]~5cni(~6(c~$'I=$~>Sag~?:H2~kH%N~<EPL~To6m~&lbk~6(g~wk2~",">Sak~mV5m~;_j$~;_j*~$)WM>~$@Xem~$^QV~5dTOP~=,7q~'RI:~$=dn.~",":7@2~6(X~>Sac~6(_~6(e~>Sai~"]),(40,aN ["6)}~i{X(~:y)&~(92(~V;b*~Ra(&~$^S$~lpOm~=m{k~>Sc,~?:IR~5cnjN~","6*(~$'I>J~6*.~>Sc2~?:IX~&ld<~To8>~;_kR~jb?T~n<yX~?:IV~wlR~","6*,~<EQq~<EQw~$)WNe~$A?M_~$^R}~5dTPw~=m{c~(92,~$=doT~:7AX~","6*$~>Sc.~5cnjP~$'I>L~>Sc4~"]),(41,aN ["$Sq~$Ss~$Su~$Sw~.]0wa~.]0w_~,]C5.~,]C5,~$+tg~gUT~$+qu~$k:~",")wN~$+{q~jZ&~$+y$~/z[P~/z[R~.R2_~.R2a~Ipke~Ipkc~HHAs~HHAq~","$SV~.]0w@~,]C4i~/z[2~.R2@~IpkD~HHAR~.`%o$~,YN=*~<|mL]~,EAx:~","F{sa~ESIo~2oRq~1G*$~"]),(42,aN ["Ro~Ru~Rs~3D)8~3D):~0U7a~0U7c~E2@~%o.~E/N~j8~k^u~E9J~(sZ~E6X~","5f>~5f<~3d:~3d8~Z0*~Z0,~X.&~X.(~RT~3D(u~0U7B~5ey~3cu~Z/g~","X-c~3H,}~0Q3:~GTLm~04q]~V+_~T)Z~9j&~7g}~"]),(43,aN ["$Vc~$Ve~.]0zR~.]0zP~,]C7{~,]C7y~k_~$-x6~%jq~$-uD~$-|N~(ws~","$-y]~k]N~F{vs~F{vq~ESM&~ESM$~1G-4~1G-6~2oV&~2oV(~$VH~,]C7Z~",".]0z2~ESLa~F{vR~2oUc~1G,q~.`%qq~,YN?w~,EA{,~<|mON~.R52~/z_$~","Ipn6~HHDD~"])]
def en:=fU ["~~~~~~~~~~~~~~~~)o*QLI#~@D`=W/$~'67^JAl~1;8xwCH~LEw@v;#~",")G7w%#$~0$=r>a5~`:2/t+$~)G7w%#$~~~dPq=###~~~~~~~~~~~~~","$A;}#,Y~$S<6d8Y~3^ImXn#~3S)U7##~~~~"]
lemma m4:aJ 47 (aw bD 3 47 96 cD bR bL aF hF) en=true:=by d1
def hE:=bv [(44,aN ["Ua~3D,*~3D,,~0U:R~0U:T~$la~G5k~gQ<~G2y~G:(~j_>~G76~)v(~V.o~","V.q~T,k~T,m~7k4~7k2~9m8~9m6~UF~0U:4~3D+g~T,L~V.P~9ls~7jo~","3H/o~0Q6,~04tN~GTO_~3fg~5hk~Z2X~X0T~"]),(45,aN ["$YT~$YV~$YX~$YZ~)qk~$/z:~jTB~$/wH~$0#R~g[8~$/{a~$py~F{ye~","F{yc~ESOs~ESOq~/zb4~/zb6~.R8B~.R8D~$Y:~.`%tc~,YNBi~/zaq~",".R8$~F{yD~ESOR~<|mR@~,EA}y~.]0}$~,]C:L~2oXT~1G/c~Ipq(~HHG6~"]),(46,aN ["XR~XX~XV~kX6~I7o~(mw~I4}~I<,~%tm~I9:~ow~V1a~V1c~T/]~T/_~5k}~","5k{~3iy~3iw~X8~3H2a~0Q8y~5k]~3iX~V1B~T/>~GTRP~04w@~3D.X~","0U=&~9oe~7ma~Z5J~X3F~"]),(47,aN ["$]F~$]H~$1zs~(r4~$1x&~kVk~qB~$2&}~%pT~$2$0~1G2s~1G2u~2o[e~","2o[g~Ipt:~Ipt8~HHJH~HHJF~$],~,YNEZ~.`%wT~HHJ(~Ipsu~2o[F~","1G2T~,EB%k~<|mU2~.]1$q~,]C=>~F{|6~ESRD~.R:q~/zdc~"]),(48,aN ["[D~K8L~jXZ~K5Z~)pD~$rD~K?V~gV{~K<e~7ps~7pq~9rw~9ru~Z8Z~Z8]~","X6V~X6X~[*~0Q;k~3H5R~X68~Z8<~9rV~7pR~04z2~GTUB~3D1J~0U?s~","V44~T20~3lJ~5nN~"]),(49,aN ["kN~kR~F3D~G4F~$ra>~$sb@~kT~=?EV~hU*~&n_~F3H~$,uo~$/xu~I6N~","jW.~(pc~$n]8~J7N~=@FZ~J7H~%ma~$Q?Z~D1<~H5D~k]~)qi~F3@~kP~","F3F~$ra@~kV~"]),(50,aN ["lu~F4k~G5m~$rbe~$scg~=?F}~l{~$+v8~E3m~$n&~m$~*t2~lZX~J8w~","$0{B~$o_a~K9w~=@H&~K9q~%o,~$QA&~E3e~H6k~$N={~*t6~F4g~lw~F4m~","$rbg~=?G$~"]),(51,aN ["h]~ha~hc~=?Be~J4Z~K5]~$+q{~E/T~hR8~&km~jT<~(mq~J4_~$0w*~F0T~","$r^N~=@Ci~hk~J4V~D.J~)nw~H2R~%jo~$Q<i~F0N~$nYF~h_~he~J4]~"]),(52,aN ["j(~=?D0~j.~J6&~K7(~$k4~j2~F1}~$,tH~$/wN~I5(~*q@~lWg~G2}~","$s`w~=@E4~j6~K7$~E0s~)pB~H3y~&m<~$R?6~F1u~$nZm~j*~=?D2~J6(~"]),(53,aN ["q2~q6~J=0~K>2~$+zP~E8*~j]m~(vF~hZi~&tB~J=4~$1$Z~$rg$~F9*~","=@L>~F9$~%sD~$QE>~H;(~)wL~J=,~D6{~q@~$nbw~q:~q4~J=2~"]),(54,aN ["rX~J>V~K?X~*yq~la<~F:R~$,|y~$0%$~I=X~$se~rc~$siL~G;R~=@Me~","G;L~%tk~$QFe~I=P~*yu~J>R~D8F~$NC_~$ndB~=?Lc~rZ~J>X~"])]
def em:=fU ["~~~~~~~~~~~~~~~~+5,$gcY~F9GBtUH~)?o{_$5~'h*?>jm~T_u}tdl~","(HW?d#$~+`qv5Kl~l>l2M,Z~(HW?d#$~~~$4QImA##~~~~~~~~~~~~~","%7L^A3#~$S<6d8Y~6|-W?Wl~6oar;##~~~~"]
lemma m3:aJ 47 (aw bD 3 47 96 cD bR bL aF hE) em=true:=by d1
def hD:=bv [(55,aN ["n@~nD~jY{~(sT~F6:~$,xa~$/{g~I9@~hWw~&qP~J:@~$n`*~=@IL~nN~","F62~H86~)tZ~$QBL~J::~D4.~%pR~nH~F68~$rd2~nB~"]),(56,aN ["og~$+y*~E6_~*w$~l^J~$ps~oq~J;i~$1#4~K<i~$obR~=@Js~ou~G8Z~","I:_~)v&~$RDu~J;a~D5T~&r{~=?Iq~F7_~$reX~oi~"]),(57,aN ["$kZ~$k]~ESay~ESaw~Iq'N~Iq'L~,EB4B~,EB4D~ESaX~Iq'.~,EB4$~","/zrw~,YNSo~.]13*~1G@i~.`&*i~.RI*~2ojZ~,]CKR~F|/J~$k@~<|mdF~","HHX<~"]),(58,aN ["jX~T@c~T@e~ZFo~ZFq~05-g~05-e~T@D~ZFP~05-F~5|c~0QJ$~3D?_~8#g~","3HCg~3z_~:%k~0UN,~VBH~j>~GTdV~XDL~"]),(59,aN ["$nL~$nN~,EB74~,EB76~HH[N~HH[L~F|2<~HH[.~,EB6q~,YNVa~.RKw~","2omL~.]15w~.`&-Z~/zui~1GCZ~,]CND~$n2~ESdJ~Iq){~<|mg8~"]),(60,aN ["mJ~050X~050V~XG]~XG_~VE:~XG>~0508~0QLq~3}P~:(]~3DBP~3HFX~","6$T~8&X~0UPy~m0~TC6~ZIB~GTgH~"]),(61,aN ["$q>~$q@~HH_@~HH_>~HH^{~F|5.~,EB9c~/zxZ~,]CQ6~.`&0L~1GFL~","2op>~,YNYR~.]18i~.RNi~<|mj*~ESg<~Iq,m~$q$~"]),(62,aN ["p<~XJN~XJP~XJ0~VH,~053*~6'F~0USk~3HIJ~8)J~:+N~0QOc~3DEB~4%B~","GTj:~TF(~ZL4~o}~"]),(63,aN ["$t0~$t2~Iq/_~ESj.~,EB<T~,]CT(~.RQZ~2os0~.`&3>~1GI>~,YN]D~",".]1;Z~/z{L~F|7{~<|mlw~$sq~HHam~"]),(64,aN ["s.~ZO&~THu~055w~0UV]~4(4~:.@~3HL<~8,<~0QRT~3DH4~6*8~VJy~","GTm,~ro~XL}~"]),(65,dN "H~X~H$J~]~&N~%.6~,2~Vk~Y]~Q,~Sy~%V&~S}~%[e~Ya~"),(66,aN ["VFN~5dunP~>u$c~<%-$~=LUq~:W_2~$)xl<~VFc~'sh8~%#pT~>u$g~<%-(~","$@z(k~$>*1,~"]),(67,aN ["5U,~$)Vzu~$^$2~5U@~'Qvq~>S3D~$=d?e~;_;a~$@X7H~>S3@~:6mk~",";_;]~=+eN~"]),(68,dN "w~}~VG(~5Ua~=X~:g~C<~@J~:*J~6#P~:$g~6)4~l,~i:~qk~ny~"),(69,aN ["$)6~,EAL{~<|l}B~/z0t~.Qc'~2o(W~1FYf~,YMmk~.`%Ce~,]BeN~.]0L&~","F{HG~ERzU~Ip@+~HGr9~"]),(70,aN ["$,(~$,.~2o+H~1F]V~/z3e~.Qes~.`%FW~,YMp^~.]0Nt~,]BhA~F{K9~","ER}G~IpBx~HGu+~"]),(71,aN ["$.u~/z6W~.Qhf~2o.;~1F`I~.`%II~,YMsO~.]0Qf~,]Bk3~HGww~IpEi~","ES%8~F{N*~"]),(72,dN "=$~%?<~=?t8~)CD~Gb}~$n.o~C^u~$r2w~Ie&~E`}~E`y~Ie*~"),(73,dN ":2~$PjD~=?qF~G`0~E^0~C[(~Ib8~$n+}~Ib4~$r0*~E^,~"),(74,dN "Bc~)I(~Iji~Ije~Efa~Ef]~$n4R~CdX~$r8Z~Gha~"),(75,dN "?q~$r5i~Igs~$n1a~Eck~Cag~Eco~Geo~Igw~")]
def el:=fU ["~~~~~~~~~~~~~~~~%f&#WV5~.gM-[pm~^JBcs`G~~3T{@zuY~|^Y?#$~~",";,;(1&6~|^Y?#$~~Yn4L{-m~$v%=,A##~%l>C<b##~~~~~~~~~~~~","&Uf]A<Y~(bne8a5~,}(=1=G~,vox/##~:[IW?l$~~~"]
lemma mZ:aJ 47 (aw bD 3 47 96 cD bR bL aF hD) el=true:=by d1
def gn:=bv [(76,aN ["$=.~.Qvz~<|m6:~1Fn^~F{]>~,YN&d~IpS}~,]ByG~.`%W]~ES3M~.]0`y~","HH+1~"]),(77,dN "$?{~2o?A~<|m9,~ES6>~,YN)U~HH-}~,]B|9~F{`1~.`%ZN~IpVp~.]0ck~"),(78,dN "$Bm~1FtA~.`%^A~HH0o~.]0f^~ES90~F{c#~,]C$*~IpYb~,YN,F~"),(79,dN "$E_~.`%a3~Ip]R~.]0iO~F{eo~,]C&w~ES<#~,YN/8~HH3b~"),(80,dN ":)q~>Wc*~;ckJ~$bRw~:*&~:;AT~$@]g2~$)[N_~"),(81,dN "5}w~'RCa~$@X`8~6#0~;_dP~;_dL~6#,~"),(82,dN ":$2~;cec~$=hik~$)[H{~:$B~=03T~"),(83,dN "6(Z~>Sao~6(k~6(o~>Sas~"),(84,dN "$Ss~$Sy~.]0wd~,]C51~/z[T~.R2c~Ipkh~HHAv~"),(85,dN "$Ve~.]0zU~,]C8#~F{vv~ESM)~1G-8~2oV*~"),(86,dN "$YV~$Y]~F{yh~ESOv~/zb8~.R8F~"),(87,dN "$]H~1G2w~2o[i~Ipt=~HHJK~"),(88,dN "kR~F3P~$raJ~kc~"),(89,dN "ha~hq~J4g~"),(90,dN "q6~J=<~"),(91,[6693]),(92,dN "$k]~ESa|~Iq'Q~,EB4F~"),(93,dN "$nN~,EB78~HH[Q~"),(94,dN "$q@~HH_C~"),(95,[15315])]
def dJ:=fU ["~~~~~~~~~~~~~~~~~~dD|eA##~~~~~~~~6x9dBa6~~$$g6v|##~~~~~~~~~~","~~~*rlqJY#~~~?r{0y5$~~~"]
lemma mt:aJ 47 (aw bD 3 47 96 cD bR bL aF gn) dJ=true:=by d1
def io:=fU ["Q'n?+bG~$)@1vnF5~%mXsl'+#~%*?LYVr#~Qs8_9##~$J<LcA#$~","%57QZ:f#~r8J)d##~%u9Sn|#$~(/-K5fG#~~~~~%ksCsU##~vmY/-/$~","L#P+hS#~$z9$iMl$~$b>x|<)#~$4$nVy5$~%h@T}NY#~_,)5`#$~","$K/|c)l#~'$T#qAS$~_,)5`#$~)9#o@r$~nhK3?l$~*^,1HA##~&n'W5`##~","~~~~~~~~~~$bct}YLZ~19zTB/G~9k?tzdl~%6k2m2r#~%5Grb`##~","WPFf;#$~~~"]
lemma mY:bh [ev,eu,et,es,er,ep,eo,en,em,el,dJ] io 0 47=true:=by d1
lemma nT:([(hQ.toList.map Prod.fst),(hO.toList.map Prod.fst),(hL.toList.map Prod.fst),(hK.toList.map Prod.fst),(hJ.toList.map Prod.fst),(hI.toList.map Prod.fst),(hG.toList.map Prod.fst),(hF.toList.map Prod.fst),(hE.toList.map Prod.fst),(hD.toList.map Prod.fst),(gn.toList.map Prod.fst)]).flatten=List.range 96:=by rfl
lemma po (y:Fin (4 ^ 3)->ℝ) :
   ac 3 (fun z=>(∑ i:Fin 96,∑ j:Fin 96,
     if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj cD bR i.val j.val) *
       (aa 3 (bL.get [] i.val) z*aa 3 (bL.get [] j.val) z) else 0)*bK 2 (7:ℝ) z) y =
   ∑ oid:Fin 47,aP io oid.val*ac 3 (fun z=>aa 3 (aF.get [] oid.val) z*bK 2 (7:ℝ) z) y:=by
 have h1:=bl (U:=cD) (Y:=bR) (V2:=bL) (reps:=aF)
   (f:=bK 2 (7:ℝ)) (rowIdxLists:=[(hQ.toList.map Prod.fst),(hO.toList.map Prod.fst),(hL.toList.map Prod.fst),(hK.toList.map Prod.fst),(hJ.toList.map Prod.fst),(hI.toList.map Prod.fst),(hG.toList.map Prod.fst),(hF.toList.map Prod.fst),(hE.toList.map Prod.fst),(hD.toList.map Prod.fst),(gn.toList.map Prod.fst)]) (expChunks:=[ev,eu,et,es,er,ep,eo,en,em,el,dJ])
   nT rfl (fun k hk z=>by
     s1[List.length_cons,List.length_nil] at hk;by_cases hk0:k=0
     . subst hk0;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) bT nb z
     by_cases hk1:k=1
     . subst hk1;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) bT na z
     by_cases hk2:k=2
     . subst hk2;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) bT m9 z
     by_cases hk3:k=3
     . subst hk3;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) bT m8 z
     by_cases hk4:k=4
     . subst hk4;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) bT m7 z
     by_cases hk5:k=5
     . subst hk5;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) bT m6 z
     by_cases hk6:k=6
     . subst hk6;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) bT m5 z
     by_cases hk7:k=7
     . subst hk7;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) bT m4 z
     by_cases hk8:k=8
     . subst hk8;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) bT m3 z
     by_cases hk9:k=9
     . subst hk9;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) bT mZ z
     have ab:k=10:=by o1
     subst ab;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) bT mt z)
   y
 rw[h1];a1 qj rfl;intro oid _;have ak:=a3 mY oid.val (qt _) oid.isLt;change (∑ k:Fin ([ev,eu,et,es,er,ep,eo,en,em,el,dJ]).length,aP ([ev,eu,et,es,er,ep,eo,en,em,el,dJ][k.val]'k.isLt) oid.val)*_ = _;rw[ak]
def g8:=bv [(0,aN ["B~V~4~6~_~a~H#,~H#*~g~%2~$+s~*q~k~%7~$+w~*v~Vq~Vs~X>~X<~Q2~","Q4~RZ~RX~$Sc~Ra~$YF~XD~$Sg~Rf~$YJ~XI~"]),(1,aN ["5Pi~6~5PZ~5Q,~5Q*~5cn6P~5cn6R~R`O+~$]{)~UTFj~'Qrh~SF6M~%CbJ~","V;.1~(8Y.~=+a>~=+a<~=mGc~=mGe~:6iZ~:6iX~:xP$~:xP&~jagY~;_7W~","mU_=~>S/;~kGM|~<Dyy~n<E`~?9q]~"]),(2,aN [".~0~8~:~G}a~G}_~<~$c~$+H~*F~>~$f~$+J~*I~VJ~VL~Ws~Wq~Pg~Pi~","R4~R2~$S8~R6~$Xw~Wu~$S:~R9~$Xy~Wx~"]),(3,aN ["5PT~5Pa~5P_~5cn6*~5cn6,~R`NY~$]zW~UTF=~'Qr;~SF6#~%Ca{~V;-b~","(8X_~=+`s~=+`q~=mG<~=mG>~:6i4~:6i2~:xOX~:xOZ~jag-~;_7+~mU^l~",">S.j~kGMQ~<DyN~n<E5~?9q2~"]),(4,aN ["5dunB~5dunD~5U0~5dunP~jFm,D,~$=v=/s~5dunZ~VKc;&~kq9>]p~","%hBOHZ~lWctQb~%%suSi~o~q~'/(~'/&~)R~)T~*{~*y~67yCi~Vzfl4~","$>I@a&~jG@/u:~lWb+7M~%%r,9T~VxwOr~66/(J~"]),(5,aN ["5e[Ti~5dunP~5VV~68_**~V{KQP~jG@pZV~$>J&FB~lW5We)~%%EXg0~","kpf}p7~%gp3Z}~%*zB:~%*zB8~9[&~9[(~&p:2~&p:0~&.Re~&.Rg~","kq7PD&~%h@b/m~$>GQF.~jG>@ZB~kq:&EE~%hC710~%%t]<?~lWd[:6~"]),(6,aN ["5duoi~5duok~$T#pu~%Cfa~$VshX~(8^D~jG@/vb~$>I@bL~67yE5~VzfmZ~",".JV6N~.JV6L~$('8fS_~$('8fSa~$y+SGX~$y+SGV~$WCf{0~$WCf{2~","lWctS,~%%suU4~%hBOJ&~kq9>_:~5dup'~VKc<L~$=v=1?~jFm,ER~"]),(7,aN ["5e[V4~lWd[;]~%%t]=e~kq:&Fk~%hC72V~5Vp~w>:~$X@7r~&l5y~%+-eL~","%+-eN~H#<~H#:~&<uy~&<u{~'#]F~'#]D~kpf}q]~%gp3]H~%%EXhV~","lW5WfN~jG@p]#~$>J&Gi~V{KRx~68_+P~"]),(8,aN ["y~}~$$~$&~<Y~9h~B=~?K~$,#}SN~$,#}SP~$+}Q#e~$.(-_.~$+|-V,~","$+|-V.~$+z]1e~$.%8ag~W6~W8~QR~QT~k-~h;~pl~mz~"]),(9,aN ["{~}~VG,~5dS}V~h'q~g(;~&a)@~k2'~=09a~>S[X~:;<>~;_jX~;/3X~","$,wO~>(5(~$1&;~"]),(10,aN ["%F~0>tn|X~GSze~&@K~%@o~TcXC~)JZ~6WVS$~5XHHc~4SPO$~3T:<R~","j1c[~F5(~m*e+~J>o~"]),(11,aN ["%D~%L~%J~9h~<Y~?K~B=~$o`;:~$o`;<~$n3fP~&skEu~$lk=s~$lk=u~","$k>tP~&pvHR~GJ:~GJ8~CF2~CF0~h;~k-~mz~pl~"]),(12,aN ["$,*~$,.~B=~?K~<Y~9h~$,$e<&~$.'Ao_~$.(nDJ~$.(nDH~$+|p>_~","$.$L}_~$.%yG(~$.%yG&~<u;D~<u;B~:%Ca~:%C_~oE~r7~ib~lS~"]),(13,aN ["$,,~$,.~&[zT~&Zzz~l1]~&`)f~0wE]Of~06|Y1n~/MOA^f~.i%TPK~&}nj~","m%Zc~'&xU~j4mk~"])]
def eg:=fU ["~~~~~%)=xZM##~W=IC;#$~~]xcQ;##~ImlLQ##~LpX]bl#~'s*|Khl$~","q`irS#$~q`irS##~~bHV-7l#~~~~nlOI{5#~p.M)'#$~~~~~I@N1C#$~","Fqp^W##~~~'5bTXCG$~%o1===G#~AKi7c5#~`uSLGG#~1lOY#l$~CQT1#$~","1lOY#l#~AKi7c5#~&Z1hg85#~%)}9a7G$~~~~$@vNf##~?OTY##~GGwE##~","&,-j1`#~((H^HA#~"]
lemma mS:aJ 47 (aw bD 3 47 64 fE cU cJ aF g8) eg=true:=by d1
def g7:=bv [(14,aN ["+*~T_NW~T^N{~*J7~TbXg~5XHNG~6WVXd~3T:B7~4SPTd~U%Bk~>#+b~","U)LV~;2=j~"]),(15,aN ["+(~?K~B=~9h~<Y~$pG#m~&s$VJ~&tP,6~&tP,4~$mR&J~&p/eJ~&q[.o~","&q[.m~GOw~GOy~CKo~CKq~r7~oE~lS~ib~"]),(16,aN ["%?0~%?2~:<~%?<~&6TKR~&6TKT~&f=b}~&f=b{~%?H~g&o~T^MT~&ZyR~","%>jhJH~%>jhJJ~%`R;Y<~%`R;Y:~1mi8~1mi:~$N^pqN~$N^pqL~ijnD~",":h>B~l_f(~=]6&~"]),(17,aN ["&@2~%?<~;c~&eV{V~&eV{T~&7;2y~&7;2{~:i?D~ikoG~=^7(~l`g+~","%`QTrq~%`QTro~%>kN1o~%>kN1q~$N^//(~$N^//&~2SO_~2SOa~"]),(18,aN ["%@V~%@X~&6TL{~&6TLy~&f=dF~&f=dH~:h?j~ijok~=]7M~l_gN~%`R;Zc~","%`R;Za~%>jhKo~%>jhKq~1mja~1mj_~$N^prs~$N^pru~"]),(19,aN ["&AX~&eV|{~&eV|}~&7;4F~&7;4D~&Ar~h)=~T_P#~&[{|~%>kN3:~%>kN3<~","%`QTt<~%`QTt:~$N^/0L~$N^/0N~2SQ,~2SQ*~ikpn~:i@l~l`hQ~=^8O~"]),(20,aN [")Hw~)Hy~$Poy~)I(~TbW@~&`(>~)I4~k0Z~$O.:h3~$O^$#^~$O.:h5~","$O^$#[~$W@0VE~$W@r=n~$W@0VG~$W@r=l~inx1~:lH/~lcop~=a?n~"]),(21,aN ["*Iy~)I(~$PqD~:mI1~ioy2~=b@p~ldpq~$O]=<7~$O.|NY~$O]=<5~","$O.|N[~$y'y#n~$y(_f7~$y'y#l~$y(_f9~"]),(22,aN [")JB~)JD~lcq:~=aA9~inyV~:lIU~$O.:i[~$O^$%'~$O.:iY~$O^$%)~","$W@r?9~$W@0Wl~$W@r?7~$W@0Wn~"]),(23,aN ["*KD~*K^~l3)~TcYj~&a*h~$O]==[~$O.|P'~$O]==^~$O.|P%~$y(_g^~","$y'y%9~$y(_g`~$y'y%7~=bB:~ldr<~:mJV~iozX~"]),(24,aN [".Qvw~.Qvz~/^ol,_~0>v&Kf~j0bX~G6+~m)d(~K?r~/OR$N&~6mY&C~","0yH?@&~4lCpz~"]),(25,aN [".Qvu~.Qvz~.Qv{~.Qw#~$/*sG)~$/*sG'~??L3~=,3r~$/(#Ib~$/(#I`~","<JNl~:7Ar~lS~h;~r7~mz~5SRei~5SRel~3OH]a~3OH]d~"]),(26,aN ["3LN~3LW~3LT~%rK&g~%rK&e~nA|4~l.cs~%oV)D~%oV)B~kM#m~i9qs~h;~","lS~mz~r7~=)[j~=)[g~:4e+~:4e(~"]),(27,dN "3LP~5dUxQ~4kO|8~;.2V~$-xQ~>'4&~$2'=~>rKA~4VC[H~<&Wf~6ZI`H~"),(28,dN "1Ft>~1FtA~U$Aj~>$,c~U(KU~;3>k~04ywjA~3hrHg~.f}s-z~5oqHR~"),(29,aN ["1Ft<~1FtA~$/)Fr=~$/*2ah~>Wd[~>Wd^~$/&R%=~$/'=dE~;cg9~;cg;~","oE~pl~ib~k-~3R=Z*~3R=Z)~5VGc2~5VGc1~"]),(30,aN ["7V:~%pzP{~%qf@J~mZ8]~mZ8_~%n*_{~%nqC(~jf;:~jf;<~pl~oE~k-~ib~",":8np~:8nq~=-fS~=-fT~"]),(31,dN "7V<~&|mh~m&[e~'%wS~j5nm~:W2R~5UUpQ~=P.>~3QGdA~"),(32,aN [">Wbw~>Wby~=,22~>Wc*~'[.~'[0~(]2~(]0~>Wc4~mZ76~nAzi~??Jg~","$.(nC%~&tP*k~lpHt~=mtq~"]),(33,aN ["?>IB~>Wc*~=,3X~%f7J{~%f7Jy~%74vw~%74vy~>Wc6~mZ78~$nuNB~","$,#7gV~$.(nC#~&tP*i~&skDO~$.(-]c~"]),(34,aN [">WdB~>WdD~%f7LF~%f7LD~%74xB~%74xD~$.&[+m~&r=nX~%rK(2~$/*sHN~","$,$e=M~$pG%8~$o`<b~$,#}Tu~"])]
def ef:=fU ["~~~~~~~~~~~~~~~~~~~[,D@7G#~p.M)'#$~~Drz{5##~_R(Yl#$~~~","Fqp^W##~~AFQuY##~~~90<l@Y#~O=VY_5#~~$*T]M#$~~90<l@Y#~","%/6+n#l$~%N[);mY#~~~~%6qMt##~RO9`##~GGwE##~'^a29##~*X.M[##~"]
lemma mR:aJ 47 (aw bD 3 47 64 fE cU cJ aF g7) ef=true:=by d1
def g6:=bv [(35,aN ["?>Ji~']T~']V~(^X~(^V~$/*2c2~%qfAq~%rK(0~$/*sHL~$/(a1=~%p8k{~","$o`<d~$,#}Tw~"]),(36,aN [";ceT~;ceV~:7@2~;cec~kL}F~<JMD~;cem~jf9o~i{Vt~:y'q~$.%yE^~","&q[-H~"]),(37,aN ["<IK{~;cec~:7AX~$l%]B~$+{BuV~;ceo~jf9q~&pvG-~$.%8`@~$.%yE[~","&q[-F~"]),(38,aN [";cf{~;cf}~%oV*k~$/(#K,~$.#g9m~&oH|X~$lk??~$+|-WR~$+|p@+~","$mR'q~"]),(39,dN "<IMF~%oV*i~$/(#K*~$/'=ek~%nqDN~$lk?A~$+|-WT~$/%l?=~%mCy{~"),(40,dN "$Su~$Sy~:%lP~:%lN~<Y~9h~@r~Cd~"),(41,dN "$Sw~$Sy~/MOB+U~.i%Ty;~$-w*~;.4#~;3=E~U(L{~"),(42,dN "Ru~3T:k'~4SP}S~G4`~j0d$~j5mF~'%xz~"),(43,dN "Rs~Ct_~Cta~9h~<Y~Cd~@r~"),(44,dN "$YX~$Y]~@r~Cd~<Y~9h~"),(45,dN "$YZ~$Y]~>$+=~U$C4~$2%q~>'5M~"),(46,dN "XX~m&Z>~&|o3~K>K~m)eN~"),(47,dN "XV~Cd~@r~9h~<Y~"),(48,dN "F3D~F3F~$nYF~F3P~%70-W~%71.[~%70-Y~%71.Y~F3]~$,v(~m%Y=~>#*;~"),(49,dN "G4F~F3P~$nZm~%f2][~%f3^[~%f2]Y~%f3^^~"),(50,dN "F4k~F4m~%710'~%70/#~%710%~%70/%~"),(51,dN "G5m~%f3`'~%f2_'~%f3`)~%f2_%~j1e'~;/5%~&}p4~U%D6~"),(52,dN "J=0~J=2~$rd2~J=<~j4lE~;2<C~J=H~$1$o~"),(53,dN "K>2~J=<~$reX~"),(54,dN "J>V~J>X~"),(55,dN "K?X~'&y{~U)M}~m*fQ~>(6O~"),(56,dN "ESay~ESa|~.fig5z~Iq'T~"),(57,dN "ESaw~ESa|~ESb$~ESb#~"),(58,dN "T@c~T@j~T@k~"),(59,dN "T@e~ZFw~3Q+oS~"),(60,dN "HH_@~HH_C~"),(61,dN "HH_>~HH_C~"),(62,[432853]),(63,[432855])]
def ee:=fU ["~~~~~~~~~~~~~~~~~~~$&PZSd##~p.M)'#$~~Drz{5##~_R(Yl#$~~~","Fqp^W##~~AFQuY##~~~0olDz##~>aYgv##~~NC(S`$~~0olDz##~93W@JY$~","FDgZu5#~~~~&Tiz[##~o|l;##~lmph##~$TUF*A#~%Rcn5`#~"]
lemma mQ:aJ 47 (aw bD 3 47 64 fE cU cJ aF g6) ee=true:=by d1
def ik:=fU ["~~~~~%)=xZM##~W=IC;#$~~]xcQ;##~ImlLQ##~LpX]bl#~'s*|Khl$~","q`irS#$~q`irS##~~bHV-7l#~~~~%OHN=uY#~%SEG5/#$~~ggwxG##~","$@'.6Y#$~~I@N1C#$~$4XTyf##~~`k&m5##~'5bTXCG$~%o1===G#~","fJqG|l#~$Msdm{Y#~1lOY#l$~$wI91`$~1lOY#l#~fJqG|l#~$7i*Xjl#~","l#V6OG#~~~~*,Tw9##~$a{YS##~$Z]cQ##~,>CAO##~239y9##~"]
lemma mP:bh [eg,ef,ee] ik 0 47=true:=by d1
lemma nF:([(g8.toList.map Prod.fst),(g7.toList.map Prod.fst),(g6.toList.map Prod.fst)]).flatten=List.range 64:=by rfl
lemma pj (y:Fin (4 ^ 3)->ℝ) :
   ac 3 (fun z=>(∑ i:Fin 64,∑ j:Fin 64,
     if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj fE cU i.val j.val) *
       (aa 3 (cJ.get [] i.val) z*aa 3 (cJ.get [] j.val) z) else 0)*bK 2 (7:ℝ) z) y =
   ∑ oid:Fin 47,aP ik oid.val*ac 3 (fun z=>aa 3 (aF.get [] oid.val) z*bK 2 (7:ℝ) z) y:=by
 have h1:=bl (U:=fE) (Y:=cU) (V2:=cJ) (reps:=aF)
   (f:=bK 2 (7:ℝ)) (rowIdxLists:=[(g8.toList.map Prod.fst),(g7.toList.map Prod.fst),(g6.toList.map Prod.fst)]) (expChunks:=[eg,ef,ee])
   nF rfl (fun k hk z=>by
     s1[List.length_cons,List.length_nil] at hk;by_cases hk0:k=0
     . subst hk0;x1 au (n:=3) (nReps:=47) (r:=64) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) gd mS z
     by_cases hk1:k=1
     . subst hk1;x1 au (n:=3) (nReps:=47) (r:=64) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) gd mR z
     have ab:k=2:=by o1
     subst ab;x1 au (n:=3) (nReps:=47) (r:=64) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) gd mQ z)
   y
 rw[h1];a1 qj rfl;intro oid _;have ak:=a3 mP oid.val (qt _) oid.isLt;change (∑ k:Fin ([eg,ef,ee]).length,aP ([eg,ef,ee][k.val]'k.isLt) oid.val)*_ = _;rw[ak]
def hC:=bv [(0,aN ["s~@~g~R`O+~VFm~>3>v~5UJ~UTLM~=B~g(=~:P~$=#~C&~k2)~@4~(Fj~",":*4~=q}=~6#:~jb:-~:$P~:}$v~6(y~mV7O~kq~$,wQ~i$~E17~qT~$1&=~","nc~I;#~"]),(1,aN ["%>~$g~%2~$]{)~$=.8~m5nx~w<q~'QxK~$>D~%@r~$;R~;|~$D(~)J^~$A6~","j.5~{lZ~ltQ?~wea~;_f+~{fw~j$Sx~wkD~>ScM~$ls~F5+~$j&~$+s^~","$rV~J>r~$oe~$/}I~"]),(2,aN ["2~<~R`NY~VFB~>3>I~5T{~UTK|~<s~g'l~:&~$<Q~BV~k1W~?e~(F=~:)e~","=q|l~5}k~jb9[~:$&~:}$I~6(N~mV7#~kF~$,w%~hT~E0f~q*~$1%l~n8~","I:Q~"]),(3,aN ["$X~$c~$]zW~$=-i~m5nK~w<F~'Qwz~$=u~%@E~$;(~;O~$CX~)J1~$@g~","j-d~{l0~ltPn~we6~;_eY~{fL~j$SK~wju~>Sb|~$lH~F4Y~$iV~$+s1~","$r,~J>E~$o:~$/|x~"]),(4,aN ["$(i~$(u~c~e~H$T~$T7AP~i~>%~&Z~;3~%.B~Cd~,>~@r~Vu~Vw~Yg~Yi~","Q6~Q8~T(~T*~%V2~lS~T.~ib~%[q~r7~Ym~oE~"]),(5,aN ["'g~'s~%.~%0~$.f{~%W7<~%4~>%~$']~;3~fpi~Cd~$-@~@r~$Ww~$Wy~","$Zi~$Zk~$R8~$R:~$U*~$U,~g=X~lS~$U0~ib~gC<~r7~$Zo~oE~"]),(6,aN ["5P{~$W9X{~m~lWd9Ge~$T7AX~>%~5Q5~;3~%CbM~Cd~<,QB/v~@r~(8Y1~","$.&`2g~W$~$.((T_~Yq~$.#k5D~Q@~$.%3c_~T2~lS~F=5chU~ib~<Dy|~","r7~Gg1hHx~oE~?9q`~"]),(7,aN ["w8F~(YNg~%8~%%t:Im~%W7D~>%~w8[~;3~SF6O~Cd~$neT,t~@r~V;.3~","&rAuR~$X&~&sf<J~$Zs~&oLx0~$RB~&pqJJ~$U4~lS~/$HueS~ib~kGN#~","r7~0MDzEv~oE~n<Eb~"]),(8,aN ["Sh+o~<|m$m~5dunZ~jG@pZV~>u$m~>u$o~<%-.~<%-0~=LU{~=LU}~:W_<~",":W_>~$)xlH~W[~VFo~ZM~'shD~Qx~%#pa~Tj~>u$s~oE~<%-4~r7~$@z(w~","ib~$>*18~lS~"]),(9,aN ["%eVm~GT$}~VKc;&~$>J&FB~mwSo~mwSq~k']0~k']2~lO*}~lO+$~iZ3>~","iZ3@~Dlf8o~W[~$=.:~ZM~Uv<F~Qx~S&Dc~Tj~mwSu~oE~k']6~r7~E(gPB~","ib~E%rX_~lS~"]),(10,aN [">u&*~$VshX~kq:&Fk~%6Rc~$.)0c2~%6Oq~$.&;kN~%6XF~$.'d9@~%6UT~","$.$oA]~W[~Gfv-(O~ZM~Gfsys7~Qx~3xRfz~Tj~V`o]C~oE~>u&?~r7~","%osM1~ib~Gg2p'I~lS~Gg/9H?~"])]
def ek:=fU ["~~~~~~~9?tpl##~~~~~$_)G0A##~%t0G1`##~9IFcA##~~~~~~~0<5`K##~~","~4Rv$Y##~~~C=O65#$~~~~B0XA+#$~DZ6or##~lmph###~Xgmj|#$~","$CamU###~)IY]1#$~~~)7G2M##~~~~~~~~"]
lemma mX:aJ 47 (aw bD 3 47 64 eU cM cK aF hC) ek=true:=by d1
def ho:=bv [(11,aN ["mwU,~(8^D~%hC72V~*DN~&tnIy~*A]~&qyR:~*J2~&sE|,~*G@~&pQ)H~W[~","0M.?%M~ZM~0M,0p5~Qx~T`@3E~Tj~5y'4x~oE~mwUA~r7~FV`uW~ib~","0MF'$G~lS~0MBKE=~"]),(12,aN ["SF:L~,EAR<~$)V{&~Cd~$^$>~@r~5UL~>%~'Qv}~;3~>S3P~ZM~$=d?q~W[~",";_;m~Tj~$@X7T~Qx~>S3J~>S3L~:6mu~:6mw~;_;g~;_;i~=+eX~=+eZ~"]),(13,aN ["%CfJ~04K_~DlDGL~Cd~R`S@~@r~w<s~>%~UTK$~;3~mUcR~ZM~E%Ph<~W[~","jako~Tj~E(E_{~Qx~mUcL~mUcN~i9Aw~i9Ay~jaki~jakk~l.9Z~l.9]~"]),(14,aN ["Tnek~Cd~$)V|M~@r~F?=lb~>%~Tnf%~;3~FB2dE~ZM~FXM9M~W[~0MBl;A~","Tj~FUXAj~Qx~/$LPIA~$/)],g~$/*ouo~$/)])u~$/&RT>~$/)]2J~","$/'{#0~$/)]/X~$/)GK}~"]),(15,aN ["&l5i~Cd~DlDHt~@r~%WPD;~>%~&l6#~;3~%ZE;z~ZM~%q`m'~W[~Gg/Y>C~","Tj~%nkuC~Qx~F=9>LC~%q4gJ~%rGTR~%q4dX~%n+3}~%q4m.~%oR]o~","%q4j<~%p{+a~"]),(16,aN ["h'V~/zDH~%?H~';~=?tB~$,#LM,~)CP~,z~Gc,~Gc.~$n.{~lS~C_$~C_&~","$r3(~r7~Ie0~Ie2~Ea.~Tj~Ea(~Ea*~Ie6~ZM~"]),(17,aN ["&@0~5N4~g&o~';~lBHD~$o/4s~k*w~,z~$.IR~$.IT~Rp^}~lS~$*EJ~","$*EL~Rtc*~r7~$0KV~$0KX~$,GT~Tj~$,GN~$,GP~$0K]~ZM~"]),(18,aN [">V~';~&Ar~$/)[_w~$,#LM4~,z~*Ez~lWd=wN~Gc6~lS~T[SnU~lWd=qk~","C_.~r7~V`bzf~$W-Iq~Ie:~Tj~FcW~$W)KL~Ea2~ZM~Jg`~"]),(19,aN ["$?X~';~h)=~%q4>Z~$o/4{~,z~l-E~%%t>yV~$.I]~lS~3tgF/~%%t>ss~","$*ET~r7~5xuR?~(M?]~$0Ka~Tj~$-J#~(IA8~$,GX~ZM~$1N+~"]),(20,aN ["h$e~.QyH~$PjP~,z~=?qP~$,#LJ:~G`:~G`<~E^<~ib~C[2~C[4~IbD~oE~","$n,.~Tj~Ib>~Ib@~$r06~ZM~E^6~E^8~"]),(21,aN ["&=>~3N}~RS>R~,z~lBER~$o/2&~$.Fa~$.Fc~$,Dc~ib~$*BX~$*BZ~$0Hk~","oE~Rp[0~Tj~$0He~$0Hg~Rt`8~ZM~$,D]~$,D_~"]),(22,aN ["%=i~,z~$Qlz~$/)[]*~$,#LJB~$.%7du~G`D~ib~j02`~$.(,Uu~C[<~oE~","m).K~Tj~$o.W~$W-G$~IbH~ZM~$s2`~$W)HZ~E^@~"]),(23,aN ["g%4~,z~RT@|~%q4;i~$o/2.~&puKa~$.Fk~ib~;-^^~&sj=a~$*Bc~oE~",">&YI~Tj~Rq^Y~(M<k~$0Ho~ZM~Rubb~(I>F~$,Dg~"]),(24,aN ["h-:~2oAk~)I4~';~Iju~oE~Ijo~Ijq~Efm~ib~Efg~Efi~$n4_~W[~Cdc~","Cde~$r8g~Qx~Ghk~Ghm~"]),(25,aN ["&Eo~9W{~k0Z~';~$0Q@~oE~$0Q:~$0Q<~$,M8~ib~$,M2~$,M4~Rpda~W[~","$*K.~$*K0~Rthi~Qx~$.O6~$.O8~"])]
def ej:=fU ["~~~~~~~~~~~~~~~~~~~~~=UHAt##~~~KukDf##~~~dW|IG#$~~~~U{beY#$~","_M?3S##~~$P15Db#$~~/N3()#$~~~~~~~~~~~"]
lemma mW:aJ 47 (aw bD 3 47 64 eU cM cK aF ho) ej=true:=by d1
def he:=bv [(26,aN ["j0k~';~TcYj~oE~U'zM~lWd9pT~Ijy~ib~U#vE~lWd9v8~Efq~W[~5xrTx~","$W'@s~Cdm~Qx~3tlPx~$W+J_~Ghu~"]),(27,aN ["(ID~';~&a*h~oE~'%JK~%%t:r]~$0QD~ib~&|FC~%%t:x@~$,M<~W[~","V`_}C~(G6_~$*K8~Qx~T[XyC~(K@J~$.O@~"]),(28,aN ["h*H~1Fvk~$r5u~r7~Ig}~Ih$~$n1m~lS~Ecu~Ecw~Caq~Cas~Ec{~W[~Gey~","Ge{~Ih(~Qx~"]),(29,aN ["&B}~7Xi~Rtew~r7~$0NH~$0NJ~Rpao~lS~$,J@~$,JB~$*H<~$*H>~$,JF~","W[~$.LD~$.LF~$0NN~Qx~"]),(30,aN [")GT~r7~F>l;r~$.#g4.~Ih,~lS~F>h7j~$.&[1P~Ed$~$W'Ce~Ca{~W[~",">#]'~$W+MP~Gf(~Qx~;2iK~"]),(31,aN ["k.{~r7~%W#oK~&oHvu~$0NR~lS~%VzkC~&r=t<~$,JJ~(G9P~$*HF~W[~","m&1)~(KC<~$.LN~Qx~j5=M~"]),(32,aN ["SJj6~.`%o$~>Wc4~>Wc6~;ckV~*-~$bS(~,z~:*0~:*2~:;A_~:;Aa~","$@]g>~@r~$)[Nk~Cd~"]),(33,aN ["%H:4~3H,}~mZ76~mZ78~jf?X~*-~Re(*~,z~{lV~{lX~i=qa~i=qc~E(J3e~","@r~DlHw6~Cd~"]),(34,aN [">WdL~$.&[+m~$/*2c2~*-~%oV0S~,z~V`R?f~$W+Gm~kq7Utu~$W+D{~","$l*_c~@r~Gg2Rel~Cd~Gfukfr~"]),(35,aN ["mZ8N~&r=nX~%qfAq~*-~FVCWz~,z~5xes?~(K=X~%h@g`a~(K:g~$+{Gww~","@r~0MEebj~Cd~0M-}cp~"]),(36,aN ["SFc<~,YN?w~'RCm~,z~$@X`D~*-~6#<~>%~;_d]~;3~;_dV~;_dX~6#6~","6#8~"]),(37,dN "%D3:~0Q6,~UTso~,z~E(F,k~*-~wec~>%~jb8_~;3~jb8X~jb8Z~we]~we_~"),(38,aN ["i{RJ~,z~T_9(G~*-~$n}<YA~>%~i{R`~;3~Tt,/^~$W-OT~$mN&Z~$W-Lc~","lWb,bm~"]),(39,aN [":y#H~,z~3wKZ|~*-~<,j*]C~>%~:y#^~;3~41>c7~(ME@~$+|l>o~(MBN~","%%r-du~"]),(40,dN "SJdR~.]0}$~;cem~;ceo~$=hiw~@r~$)[I,~Cd~:$L~:$N~=03_~=03a~"),(41,dN "%H4P~3D.X~jf9o~jf9q~E%U6B~@r~DlHqR~Cd~{fs~{fu~l2ca~l2cc~"),(42,aN [";cg*~$.#g9m~$/'=ek~@r~F=6N#f~Cd~F<|ZwO~$W'IH~$>GVq>~$W'FV~","$nzPc~"]),(43,aN ["jf;,~&oH|X~%nqDN~@r~/$I`{d~Cd~/$4mtM~(G?4~jG>F*R~(G<B~","$,#<iw~"]),(44,dN "SFh{~,]C=>~>Say~>Sa{~6(u~6(w~6({~>%~>Sb$~;3~"),(45,dN "%D8y~0U?s~mV5{~mV5}~wk@~wkB~wkF~>%~mV6&~;3~"),(46,dN "lpOm~$W)Ei~$pC#}~$W)Bw~Vxy%u~>%~lpP'~;3~V{+5-~"),(47,dN "=m{k~(I;T~$,$a<6~(I8c~660XN~>%~=m|%~;3~68=hb~"),(48,dN "hU*~F|/J~F3]~';~$raV~*-~km~ko~"),(49,dN "&n_~VBH~$,v(~';~Ru5X~*-~$lo~$lq~"),(50,dN "$+v8~';~j1e'~*-~%W%@/~%7)(~kw~"),(51,dN "E3m~';~;/5%~*-~F>mhU~*uo~$ly~"),(52,dN "hR8~ESdJ~h{~h}~J4s~*-~"),(53,dN "&km~TC6~$i}~$j$~$0w>~*-~")]
def ei:=fU ["~~~~~~~~~~~~~~~~~~~~~QN7BU##~~~umWgM##~~~$:%dg5#$~~~~","P>yh?#$~`@sLU##~~$i9}5l#$~~1DC.=#$~~~~~~~~~~~"]
lemma mV:aJ 47 (aw bD 3 47 64 eU cM cK aF he) ei=true:=by d1
def g9:=bv [(54,dN "F1}~%7+u~i*~*-~'&qK~"),(55,dN "$,tH~*xa~$j,~*-~U)EM~"),(56,dN "hZi~Iq,m~J=H~';~"),(57,dN "&tB~ZL4~$1$o~';~"),(58,dN "$0%$~';~m*fQ~"),(59,dN "I=X~';~>(6O~"),(60,dN "hWw~HHam~"),(61,dN "&qP~XL}~"),(62,[318129]),(63,[842417])]
def eh:=fU ["~~~~~~~~~~~~~~~~~~~~~0<5`K##~~~F(n&5##~~~C=O65#$~~~~~","$e/U'##~~3}7ur#$~~h)IO#$~~~~~~~~~~~"]
lemma mU:aJ 47 (aw bD 3 47 64 eU cM cK aF g9) eh=true:=by d1
def il:=fU ["~~~~~~~9?tpl##~~~~~$_)G0A##~%t0G1`##~9IFcA##~~~~~~~$,Y(&A##~","~~$y@-3###~~~%b5aY##$~~~~$HJ8n##$~$e/U'###~lmph###~'(19<A#$~","$CamU###~E&69##$~~~)7G2M##~~~~~~~~"]
lemma mT:bh [ek,ej,ei,eh] il 0 47=true:=by d1
lemma nL:([(hC.toList.map Prod.fst),(ho.toList.map Prod.fst),(he.toList.map Prod.fst),(g9.toList.map Prod.fst)]).flatten=List.range 64:=by rfl
lemma pl (y:Fin (4 ^ 3)->ℝ) :
   ac 3 (fun z=>(∑ i:Fin 64,∑ j:Fin 64,
     if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj eU cM i.val j.val) *
       (aa 3 (cK.get [] i.val) z*aa 3 (cK.get [] j.val) z) else 0)*bK 2 (7:ℝ) z) y =
   ∑ oid:Fin 47,aP il oid.val*ac 3 (fun z=>aa 3 (aF.get [] oid.val) z*bK 2 (7:ℝ) z) y:=by
 have h1:=bl (U:=eU) (Y:=cM) (V2:=cK) (reps:=aF)
   (f:=bK 2 (7:ℝ)) (rowIdxLists:=[(hC.toList.map Prod.fst),(ho.toList.map Prod.fst),(he.toList.map Prod.fst),(g9.toList.map Prod.fst)]) (expChunks:=[ek,ej,ei,eh])
   nL rfl (fun k hk z=>by
     s1[List.length_cons,List.length_nil] at hk;by_cases hk0:k=0
     . subst hk0;x1 au (n:=3) (nReps:=47) (r:=64) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) ge mX z
     by_cases hk1:k=1
     . subst hk1;x1 au (n:=3) (nReps:=47) (r:=64) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) ge mW z
     by_cases hk2:k=2
     . subst hk2;x1 au (n:=3) (nReps:=47) (r:=64) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) ge mV z
     have ab:k=3:=by o1
     subst ab;x1 au (n:=3) (nReps:=47) (r:=64) (by d1) (by d1) bu (fun v hv z=>a8 (m:=2) (7:ℝ) v hv z) ge mU z)
   y
 rw[h1];a1 qj rfl;intro oid _;have ak:=a3 mT oid.val (qt _) oid.isLt;change (∑ k:Fin ([ek,ej,ei,eh]).length,aP ([ek,ej,ei,eh][k.val]'k.isLt) oid.val)*_ = _;rw[ak]
def fH:=fU ["Q'n?+bG~$)@1vnF5~%mXsl'+#~%*?LYVr#~Qs8_9##~]$Mv/##~$Zx+9}f#~","$-U@wQ##~%:>o?d#$~(Ux9`9G#~LpX]bl#~'s*|Khl$~kF[;l##~","&gn3&5##~&'>hWt##~7G&$sA$~L#P+hS#~$z9$iMl$~$b>x|<)#~","$>F^dzG#~6y0kBY#~KO|n`##~%4tv]Ml#~(AX/)xS$~$=7&{A##~OVN}ar$~","Co,iH5#~'ytMmA##~'Oo[$r##~'5bTXCG$~%o1===G#~`}EH$5$~","&5%;q{Y#~^$C0}5#~'**`RO`$~$RO?1#l#~CG^1|l#~$7i*Xjl#~l#V6OG#~","$[NOn/LZ~19zTB/G~9k?tzdl~%=tefHr#~%7+p>5##~Ush%h#$~,>CAO##~","239y9##~"]
lemma oL:bh [io,ik,il] fH 0 47=true:=by d1
def g5:=bv [(0,aN ["$~(~B~5Pi~VFH~VGo~5U&~5VL~s~%>~$)2~(0~$,$~*}~$.q~-o~<y~>D~",":,~;R~B]~D(~?k~A6~$=*~<(~$?w~>u~$Bi~Ag~$EZ~DX~:)k~:+6~5}q~","6$<~:$,~:%R~6(T~6){~$So~Rm~$Va~U_~$YR~XP~$]D~[B~kL~ls~hZ~j&~","q0~rV~n>~oe~$kX~jV~$nJ~mH~$q<~p:~$t.~s,~"]),(1,dN "(~6~VF<~5Tu~<m~9{~BP~?_~:)_~5}e~:#{~6(H~k@~hN~q$~n2~"),(2,aN [",~.~5PT~VF4~VGZ~5Tm~5V8~2~$X~$(L~'J~$+>~*<~$.0~-.~<e~>0~9s~",";>~BH~Co~?V~@}~$<D~;B~$?6~>4~$B(~A&~$Du~Cs~:)V~:*}~5}]~6$(~",":#s~:%>~6(@~6)g~$S.~R,~$U{~Ty~$Xm~Wk~$[_~Z]~k8~l_~hF~im~pw~","rB~n*~oP~$js~iq~$me~lc~$pV~oT~$sH~rF~"]),(3,aN ["D~H~J~G}q~H$<~H%c~N~$u~$(i~'g~$+Z~*X~$.L~-J~P~%)m~&B~'i~%.*~","%/P~,&~-L~T~${~&F~$'H~$+a~*_~,*~$-,~V]~X(~YN~Zu~Py~RD~Sk~U6~","$SJ~RH~$V<~U:~$Y.~X,~$[{~Zy~%Uu~%W@~Sq~U<~%[X~%^$~YT~Z{~$SP~","RN~Su~$Tw~$Y4~X2~YX~$ZZ~"]),(4,aN ["5Pk~5Pq~5cn6<~5e:`.~5dSxc~R`No~$]zm~5P{~w8F~UTFR~'QrP~Tn`,~","&l0*~$'Hf8~5Pw~$]zi~%Cb4~$*=]w~$)VvP~'QrL~(8Xs~SF64~%Cb2~","w8@~5Pu~V;-s~(8Xq~&l0$~Tn`&~=+a(~=mGN~?9q@~>S.u~:6iD~:xOk~","<Dy]~;_76~jagB~;_7@~i{$w~:xOu~mU_&~>S/$~lowZ~=mGX~$>I}g~","$=d;@~;_7<~<Dyc~$A>uJ~$@X3$~>S.{~?9qF~kGMc~<Dya~:xOo~i{$q~","n<EF~?9qD~=mGR~lowT~"]),(5,aN ["VFJ~VFN~5dunB~5e[Ti~VFT~$=-{~U4Ta~'2%_~Sh+o~%eVm~V]#R~(YNP~",">u$T~?Zf{~<%,q~<fo<~=LUc~>3=.~:W_$~;>EJ~kiCB~<fo@~n^;&~?Zg$~","j@uP~;>EN~m5m4~>3=2~$)xl0~$*_RV~VFV~$'jZs~'sh,~(YNR~%#pH~","%eVo~U4Tg~'2%e~VFZ~$=.&~'sh0~Uv<2~%#pL~S&DN~>u$Z~?Zg&~<%,w~","<foB~$@z(_~$A`k*~$>*0{~$>ksF~>u$_~mwSa~<%,{~k'[}~m5m:~>3=8~","j@uV~;>ET~"])]
def ed:=fU ["%3=ub###~~&%^1bO##~~&Ld.lW##~(dh/aA#$~~%kY&<M#$~~+i$y*A##~~~","~~~8$75]A#$~2Zgpx##~~7nAMW##~&x&h&n##~~_,)5`#$~(Tn.Br##~~","_,)5`#$~~~~~~~~~~~~~~~%1gXsQ##~~~~~~~~"]
lemma mO:aJ 47 (aw bD 3 47 96 de cy bL aF g5) ed=true:=by d1
def g4:=bv [(6,aN ["VGq~5duoi~5e[V4~>3>_~m5na~j@v}~;>F{~>u&*~mwU,~k'^H~<%.F~",">u%{~?ZhF~<fpc~<%.<~>3>T~=LW.~:W`J~;>Fq~Uv=X~'siV~%#qs~S&Eu~","U4V2~'2'0~$=/L~VH&~$*_S}~$)xmV~VG}~$'j]>~'siR~(YOy~%eX:~","%#qo~j@vw~;>Fu~>3>X~m5nZ~<fpg~kiDi~n^<L~?ZhJ~?ZhL~>u&&~<%.B~","<fpi~$@z**~$A`lP~$>ktm~$>*2F~Sh-:~%eX8~(YOw~V]$y~$=/F~VG{~","U4V,~'2'*~"]),(7,aN ["5U(~5U,~5U2~w<X~V;20~(8^.~Tnd>~&l4<~SF:L~%CfJ~$)Vzi~$*=b4~","$^$&~%CfL~5U4~$'HjP~'Qve~(8^0~TndD~&l4B~$^$*~R`S,~5U8~w<_~","'Qvi~UTJk~>S38~?9u_~$=d?X~$>J'$~;_;T~<D}{~$@X7<~$A>yc~>S3<~","mUc>~i{)4~:xT2~;_;X~jakZ~lo{s~=mKq~>S32~?9uX~:6m]~:xT(~;_;N~","<D}u~=+e@~=mKg~kGQ{~<D}y~lo{m~=mKk~n<I_~?9u]~i{).~:xT,~"]),(8,aN ["5VN~UTL6~'Qx4~5V_~w>*~R`TR~$^%P~Tnek~&l5i~$*=cZ~$)V|4~$^%L~","%Cgs~$'Hkw~5VZ~'Qx0~(8_V~SF;s~%Cgq~&l5c~Tnee~V;3V~(8_T~w>$~","5VX~?9w*~>S4_~$=dA$~$>J(J~<E$F~;_<{~$@X8c~$A>{.~i{*T~:xUR~","?9w(~n<K*~lo}8~=mM6~<E$D~kGSF~>S4X~?9w$~:xUN~:6o(~;_<u~<E$@~","=mM2~=+fg~=mM<~lo}>~;_=$~jam&~:xUX~i{*Z~>S4c~mUde~"]),(9,aN ["u~w~y~{~VG$~VG&~5U]~5U_~=*~g(&~:8~$<g~Bi~k1m~?w~(FR~=T~=V~",":c~:e~C8~C:~@F~@H~:)w~=q}&~5}}~jb9q~:$8~:}$_~6(a~mV78~:*F~",":*H~6#L~6#N~:$c~:$e~6)0~6)2~kX~$,w:~hg~E0{~q<~$1&&~nJ~I:g~","l(~l*~i6~i8~qg~qi~nu~nw~"]),(10,aN ["%@~%F~%D~GSz_~GSz]~04CN~04CL~$>,~%@Z~$;:~;e~$Ck~)JF~$@y~j-y~","57k~57i~35g~35e~9;s~9;q~79o~79m~{lB~ltQ(~weH~;_eo~{f_~j$Sa~","wk,~>Sc6~3GYo~3GYm~0Pa,~0Pa*~3CUg~3CUe~0Te4~0Te2~$lZ~F4o~","$ii~$+sF~$r>~J>Z~$oL~$/}2~UXP~UXN~SVL~SVJ~Y]X~Y]V~WZT~WZR~"]),(11,aN ["$)4~$)6~,EALw~,EALy~<|l}>~<|l}@~=0~h(}~%<B~h&0~j/D~h.a~)F.~","h+o~/z0q~/z0o~.Qc$~.Qb}~2o(T~2o(R~1FYc~1FYa~j$Ws~Ts9T~kGzk~","6$N~ltIs~Ts3q~n<x2~6*2~,YMmg~,YMmi~.`%Ca~.`%Cc~,]BeJ~,]BeL~",".]0K}~.]0L$~$+tm~hVP~F0V~hS_~$0#X~h]4~J:B~hYB~F{HD~F{HB~","ERzR~ERzP~Ip@(~Ip@&~HGr6~HGr4~"])]
def ec:=fU ["~~~~~~~~~~~~~~~~2Zgpx##~~-H28=##~&#fG0Q##~~$0IDC`#$~","(Tn.Br##~~$0IDC`#$~~~~~~~~~~~~~~~~MfnG##~[},5##~0wj9G##~","0wj9G##~~~~"]
lemma mN:aJ 47 (aw bD 3 47 96 de cy bL aF g4) ec=true:=by d1
def g3:=bv [(12,aN ["(2~04F@~04F>~GS}P~GS}N~$>2~&AV~g#i~&>e~(Gy~&G:~k-T~&DH~5:Z~","5:]~38V~38X~9>c~9>e~7<_~7<a~:}(q~&peR~<EJi~wfu~=quq~&p_o~","?:H0~wlX~0Pcy~0Pcw~3G]a~3G]_~0Th&~0Th$~3CXX~3CXV~E2F~&p*~","$,r}~&m8~I<2~&ui~$0|i~&rw~U[@~U[B~SY<~SY>~Y`H~Y`J~W^D~W^F~"]),(13,aN ["$,&~$,(~$,*~$,,~j)Z~k,.~j&i~(@o~j/>~g-e~j,L~$BJ~2o+D~2o+F~","1F]R~1F]T~/z3a~/z3c~.Qeo~.Qeq~j$Wy~Ts9N~>S[,~To2T~ltIy~Ts3k~",";_j,~To88~.`%FT~.`%FR~,YMpZ~,YMpX~.]0Nq~.]0No~,]Bh>~,]Bh<~","J7P~jXT~$/v(~jUc~F9,~j_8~$+w_~j[F~F{K6~F{K4~ER}D~ER}B~IpBu~","IpBs~HGu(~HGu&~"]),(14,aN ["+$~+*~+(~(B4~)Dc~(?B~j(:~(Gs~%F>~(E&~AH~9AV~9AT~7?R~7?P~5=N~","5=L~3;J~3;H~:}(w~&peL~mV0.~&l^R~=quw~&p_i~jb>.~&ld6~3G`P~","3G`R~0Pfi~0Pfk~3C[H~3C[J~0Tjq~0Tjs~$0yw~(r.~I3]~(o<~$,{R~","(wm~E58~(t{~U_2~U_4~S].~S]0~Yc:~Yc<~Wa6~Wa8~"]),(15,aN ["$.s~$.u~j)a~l-*~)@J~l*8~Bo~l2i~%B&~l/w~/z6T~/z6R~.Qhc~.Qha~","2o.8~2o.6~1F`F~1F`D~:)}~=q|{~To14~?:Cs~:$>~:}$X~To6s~<EQs~",".`%IF~.`%ID~,YMsL~,YMsJ~.]0Qc~.]0Qa~,]Bk0~,]Bk.~lY2~I7u~lV@~","$0xP~l_q~E9P~l]$~$,z,~HGws~HGwu~IpEe~IpEg~ES%4~ES%6~F{N&~","F{N(~"]),(16,aN ["-q~(B:~*E_~k'q~*Bm~$Cq~*KB~g)L~*HP~5@>~5@@~3>:~3><~9DF~9DH~","7BB~7BD~{lH~ltP}~&l]2~n<su~{fe~j$SZ~&lbq~kH&u~3GcB~3GcD~","0PiZ~0Pi]~3C_:~3C_<~0Tmc~0Tme~*rg~$/z@~*ou~J6*~*xJ~$+{w~*uX~","F7a~Wd*~Wd(~Yf.~Yf,~S_}~S_{~Ub&~Ub$~"]),(17,aN ["<{~=$~%?0~&@2~=?t*~=@u,~)C8~*D:~h'V~&@0~%?4~g&Z~l+_~*D8~)C<~","k*c~Gbo~Hcq~$n.c~$o/e~C^g~D_i~$r2k~$s3m~$+F8~D_m~$+F>~D_s~","$/J@~Hcu~$/JF~Hc{~Ids~Jeu~E`q~Fas~E`k~Fam~Idy~Je{~$-H<~Faq~","E`u~$,G@~$1LD~Jey~Id}~$0KH~"]),(18,aN [">F~%@V~&AX~=@vR~=?uP~)D_~*Ea~>V~$?X~$?R~>P~j+,~(Ca~(CZ~j+&~","Gd:~He<~$o10~$n0.~C`2~Da4~$s58~$r46~$,Hg~Eb@~$-Ic~Fc<~$0Lo~","IfH~$1Mk~JgD~Jg@~If>~Eb<~Fc>~Fc8~Eb6~IfD~JgF~$+Ge~Da>~Da8~","$+G_~$/Km~HeF~He@~$/Kg~"])]
def eb:=fU ["~~~~~~~~~~~~~~~~-H28=##~~-H28=##~%?:Eej##~~$0IDC`#$~","%iv(`x##~~$0IDC`#$~~~~~~~~~~~~~~~~k8E###~[},5##~7:a;G##~","7:a;G##~~~~"]
lemma mM:aJ 47 (aw bD 3 47 96 de cy bL aF g3) eb=true:=by d1
def g2:=bv [(19,aN [":.~:2~$Pj8~$Qk:~=?q8~=@r:~:>~$;@~h$e~&=>~j&o~(?H~l(m~*AF~","G_}~Ha$~E^$~F_&~CZu~D[w~Ib,~Jc.~$+CF~D[{~E^(~$,DN~$/GN~Ha(~","Ib0~$0HV~$n+q~$o,s~Ib&~Jc(~$r/y~$s0{~E]y~F^{~$+CL~D]&~$-EJ~","F_$~$/GT~Ha.~$1IR~Jc,~"]),(20,aN [";T~$Pk_~$Qla~=@sa~=?r_~$<a~;_~%=i~g%4~(@i~j(4~)Aq~k)<~GaH~","HbJ~F`L~E_J~C]@~D^B~JdT~IcR~D^L~$+Ds~$-Fq~F`J~HbT~$/H{~$1Jy~","JdR~$n-<~$o.>~JdN~IcL~$r1D~$s2F~F`F~E_D~D^F~$+Dm~E_N~$,Eu~","HbN~$/Hu~IcV~$0I}~"]),(21,aN ["B_~Bc~)Hw~*Iy~l1B~*Iw~%Ds~g,>~h-:~&Eo~)H{~k0F~Ij]~Jk_~IjV~","JkX~EfT~FgV~EfN~FgP~Ija~$0Q,~$-M{~FgT~EfX~$,M$~$1R(~Jk]~","$n4F~$o5H~CdJ~DeL~$r8N~$s9P~GhR~HiT~$+K}~DeV~$/P$~HiX~$/P*~","Hi_~$+Kw~DeP~"]),(22,aN ["D*~)JB~*KD~D:~$E<~(I>~j0e~j0k~(ID~$E6~D4~Jm*~Il(~Ik}~Jm$~","Fh}~Eg{~Egu~Fhw~$+MB~Dfw~Hk*~$/QP~$/QJ~Hk$~Df}~$+MH~$n5m~","$o6o~Dfs~Ceq~$r9u~$s:w~Hj{~Giy~Jm(~$1SN~Eh$~$,NJ~Fh{~$-OF~","Il,~$0RR~"]),(23,aN ["?m~?q~?}~$A$~l.P~*G*~j,R~(E,~h*H~&B}~$r5]~$s6_~Ige~Jhg~$n1T~","$o2V~Ec]~Fd_~$/M8~Hfm~$-K.~Fdc~$+I0~Dbe~$1O6~Jhk~CaX~DbZ~","Ecc~Fde~Gea~Hfc~Igk~Jhm~$/M2~Hfg~Ecg~$,J2~$+I*~Db_~Igo~$0N:~"]),(24,aN ["A8~(FL~j-s~%CL~g*s~$BD~AB~)GT~k.{~$s8*~$r7(~Ii0~Jj2~$o3}~","$n2{~Ee(~Ff*~$+JP~Dd*~$0Oa~Ii:~$/NX~Hh2~$,KX~Ee2~Dd&~Cc$~","Ee.~Ff0~Hh.~Gg,~Ii6~Jj8~$+JV~Dd0~Jj6~$1P]~$/N_~Hh8~Ff.~$-LT~"]),(25,aN ["$=,~$=.~.Qvw~.Qvu~<|m66~<|m68~1FnZ~1FnX~V?au~jf@k~i{Q$~SFdc~","V?[6~mZ2k~lpNF~SFjF~F{]:~F{]<~,YN&a~,YN&_~IpSy~IpS{~,]ByD~",",]ByB~$-vk~m*~hm~E0u~$2%V~ri~nP~I:a~.`%WX~.`%WZ~ES3J~ES3H~",".]0`u~.]0`w~HH+.~HH+,~"]),(26,aN ["<*~3LN~3LP~GT6H~GT6F~7PV~7PX~(=1s~;cli~:x|}~%D4a~(=,4~>W^i~","=mzD~%D:D~Up:~Up8~0Pwo~0Pwq~YtB~Yt@~0T{w~0T{y~G4D~$n,~$io~","$+s@~K>0~$sk~$oR~$/},~3GqX~3GqV~Sn4~Sn6~3CmP~3CmN~Wr<~Wr>~"])]
def ea:=fU ["~~~~~~~~~~~~~~~~B8Pcr##~~B8Pcr##~)$Ml>%##~~$5B[E7#$~",")N.N93##~~$5B[E7#$~~~~~~~~~~~~~~~~?OTY##~?OTY##~)zt.5##~",")zt.5##~~~~"]
lemma mL:aJ 47 (aw bD 3 47 96 de cy bL aF g2) ea=true:=by d1
def g1:=bv [(27,aN ["$?y~$?{~2o?>~2o?<~<|m9(~<|m9*~n@yH~$bT:~$^Ku~:y#B~kK|&~$bNV~","$^QX~=m{e~ES6:~ES6<~,YN)R~,YN)P~HH-y~HH-{~,]B|6~,]B|4~%mc~","E3g~$-sy~%l<~%sF~I=R~$1}e~%q{~F{`.~F{`,~.`%ZJ~.`%ZL~IpVm~","IpVk~.]0cg~.]0ci~"]),(28,aN [">w~9UL~9UN~GT9:~GT98~?>IF~Re)<~R`{w~i{RD~<IL$~Re#X~Ra&Z~","lpOg~Sq(~Sq&~0Pza~0Pzc~Wu0~Wu.~0U#i~0U#k~gT.~$+v2~G1R~gRc~","gYm~$0$y~K;>~gXF~Us*~Us,~3GtJ~3GtH~Yw2~Yw4~3CpB~3Cp@~"]),(29,aN ["$Bk~$Bm~1Ft>~1Ft<~>Wc&~SJk]~V;Y{~=mv,~;ce_~SJey~V;`_~:y),~",".`%^>~.`%^<~HH0k~HH0m~.]0fZ~.]0fX~ES9,~ES9.~jW4~K9s~$/u}~","jUi~j]s~G;N~$+wX~j[L~F{b{~F{by~,]C$&~,]C$(~IpY_~IpY]~,YN,B~",",YN,D~"]),(30,aN ["Ai~7V:~7V<~mZ7(~%H;Z~(9*y~lpJ.~jf9a~%H5w~(90]~i{X.~3Gw:~","3Gw<~Ww}~Ww{~3Cs2~3Cs4~Ssu~Sss~(pi~$1|>~I3V~(oB~(vL~$-}u~","E52~(u&~Uuw~Uuy~0U&]~0U&Z~Yz$~Yz&~0P}T~0P}R~"]),(31,aN ["$E]~$E_~'VJR~<IS.~lpH]~'RE$~'VDo~?>E.~i{V]~'RJc~.`%a0~.`%a.~","Ip]N~Ip]P~.]0iL~.]0iJ~F{ek~F{em~$/xo~)s6~)ny~K7&~$+zJ~)xu~",")t]~G8]~,]C&s~,]C&u~ES;{~ES;y~,YN/4~,YN/6~HH3_~HH3]~"]),(32,aN ["DZ~UXzT~kL(0~=mtZ~UTu&~UXtq~n@u0~:y'Z~UTze~3Gz,~3Gz.~Y|s~","Y|q~3Cv$~3Cv&~Uxk~Uxi~I6H~kY]~kUD~$1yL~E8$~k`@~k[(~$-{(~","0U)N~0U)L~Sve~Svg~0Q%F~0Q%D~Wzm~Wzo~"]),(33,aN [":)m~:)q~>Wbw~?>IB~;ck>~<IQe~$bRk~%H:6~SJj6~%H:4~kL&e~<IQc~",";ckB~jf?D~$bRo~Re'q~:)s~5crj>~:;AF~:}(m~$@]g&~$ACML~$)[NR~","$*B5y~Ts8(~&pd&~ltOV~=q{T~ltO]~=q{Z~Ts8.~&pd,~"]),(34,aN [":+8~>WdB~?>Ji~;cle~<IS0~%H;]~$bT6~>WdL~mZ8N~UX{{~'VKy~(=3>~","V?c@~n@zo~?>Jm~5crke~:+>~:;Bm~:}*8~$@]hL~$ACNs~$*B7D~$)[Oy~","j$YD~:}*B~{mo~:+H~{mi~:+B~j$Y>~:}*<~"]),(35,aN ["5}s~5}w~'RCT~(9*{~$@X`,~$A?FR~i{Py~:x|w~SFc<~%D3:~'RCX~UTsZ~","lpHc~=mta~6#$~$'I7@~;_dD~<EJk~;_d>~<EJe~5}y~5cncD~6#(~weN~",";_dH~jb8J~n<rN~?:BL~To1.~&l],~"]),(36,aN ["6$>~(9,F~'RD{~$@XaR~$A?Gy~R`}B~$^M@~i{RJ~:y#H~lpJ(~=mv&~","(9,D~V;[F~$'I8g~6$J~;_ek~<EL6~;_ee~<EL0~5cndk~6$D~kG|6~<EL4~","wfo~6$H~&l^X~To2Z~>S]R~mV1T~"])]
def d9:=fU ["~~~~~~~~~~~~~~~~7nAMW##~~7nAMW##~%?:Eej##~~$+P-B-#$~","&c6HV9##~~$+P-B-#$~~~~~~~~~~~~~~~~yN^l##~yN^l##~4+ehG##~","4+ehG##~~~~"]
lemma mK:aJ 47 (aw bD 3 47 96 de cy bL aF g1) d9=true:=by d1
def g0:=bv [(37,aN [":$.~:$2~;ceT~<IK{~>W]B~mZ1D~$bM0~Rd}2~SJdR~%H4P~n@se~?>Cc~","$=hi_~$>NP*~$)[Ho~$*B0:~:$4~5crdZ~=03F~=qum~j$R:~:}#8~Ts2J~","&p^H~Ts2D~&p^B~j$R4~:}#2~"]),(38,aN [":%T~;cf{~<IMF~(=-Z~V?]]~kK}L~<IMJ~;cg*~jf;,~UXv<~'VF:~$=hk*~","$>NQP~$*B1a~$)[J:~5crf&~:%Z~=04m~=qw8~{h*~:%_~ltK>~=qw<~","ltKD~=qwB~{h0~:%e~"]),(39,aN ["6(V~6(Z~'RI<~UTy>~i{Vc~:y'a~lpN@~=mz>~SFh{~%D8y~>Saa~?:H,~","6(]~5cni(~6(c~$'I=$~>Sag~?:H2~kH%N~<EPL~To6m~&lbk~6(g~wk2~",">Sak~mV5m~"]),(40,aN ["6)}~i{X(~:y)&~(92(~V;b*~Ra(&~$^S$~lpOm~=m{k~>Sc,~?:IR~5cnjN~","6*(~$'I>J~6*.~>Sc2~?:IX~&ld<~To8>~;_kR~jb?T~n<yX~?:IV~wlR~","6*,~"]),(41,aN ["$Sq~$Ss~$Su~$Sw~.]0wa~.]0w_~,]C5.~,]C5,~$+tg~gUT~$+qu~$k:~",")wN~$+{q~jZ&~$+y$~/z[P~/z[R~.R2_~.R2a~Ipke~Ipkc~HHAs~HHAq~"]),(42,aN ["Ro~Ru~Rs~3D)8~3D):~0U7a~0U7c~E2@~%o.~E/N~j8~k^u~E9J~(sZ~E6X~","5f>~5f<~3d:~3d8~Z0*~Z0,~X.&~X.(~"]),(43,aN ["$Vc~$Ve~.]0zR~.]0zP~,]C7{~,]C7y~k_~$-x6~%jq~$-uD~$-|N~(ws~","$-y]~k]N~F{vs~F{vq~ESM&~ESM$~1G-4~1G-6~2oV&~2oV(~"]),(44,aN ["Ua~3D,*~3D,,~0U:R~0U:T~$la~G5k~gQ<~G2y~G:(~j_>~G76~)v(~V.o~","V.q~T,k~T,m~7k4~7k2~9m8~9m6~"]),(45,aN ["$YT~$YV~$YX~$YZ~)qk~$/z:~jTB~$/wH~$0#R~g[8~$/{a~$py~F{ye~","F{yc~ESOs~ESOq~/zb4~/zb6~.R8B~.R8D~"]),(46,aN ["XR~XX~XV~kX6~I7o~(mw~I4}~I<,~%tm~I9:~ow~V1a~V1c~T/]~T/_~5k}~","5k{~3iy~3iw~"]),(47,aN ["$]F~$]H~$1zs~(r4~$1x&~kVk~qB~$2&}~%pT~$2$0~1G2s~1G2u~2o[e~","2o[g~Ipt:~Ipt8~HHJH~HHJF~"]),(48,aN ["[D~K8L~jXZ~K5Z~)pD~$rD~K?V~gV{~K<e~7ps~7pq~9rw~9ru~Z8Z~Z8]~","X6V~X6X~"]),(49,aN ["kN~kR~F3D~G4F~$ra>~$sb@~kT~=?EV~hU*~&n_~F3H~$,uo~$/xu~I6N~","jW.~(pc~"]),(50,aN ["lu~F4k~G5m~$rbe~$scg~=?F}~l{~$+v8~E3m~$n&~m$~*t2~lZX~J8w~","$0{B~"]),(51,dN "h]~ha~hc~=?Be~J4Z~K5]~$+q{~E/T~hR8~&km~jT<~(mq~J4_~$0w*~"),(52,dN "j(~=?D0~j.~J6&~K7(~$k4~j2~F1}~$,tH~$/wN~I5(~*q@~lWg~"),(53,dN "q2~q6~J=0~K>2~$+zP~E8*~j]m~(vF~hZi~&tB~J=4~$1$Z~")]
def d8:=fU ["~~~~~~~~~~~~~~~~Qq:Ul##~~W(p3K##~&8Uf[+##~~$0IDC`#$~","&MF*+`##~~$0IDC`#$~~~~~~~~~~~~~~~~$:|5G##~$:|5G##~0wj9G##~","0wj9G##~~~~"]
lemma mJ:aJ 47 (aw bD 3 47 96 de cy bL aF g0) d8=true:=by d1
def gZ:=bv [(54,dN "rX~J>V~K?X~*yq~la<~F:R~$,|y~$0%$~I=X~$se~rc~"),(55,dN "n@~nD~jY{~(sT~F6:~$,xa~$/{g~I9@~hWw~&qP~"),(56,dN "og~$+y*~E6_~*w$~l^J~$ps~oq~J;i~$1#4~"),(57,dN "$kZ~$k]~ESay~ESaw~Iq'N~Iq'L~,EB4B~,EB4D~"),(58,dN "jX~T@c~T@e~ZFo~ZFq~05-g~05-e~"),(59,dN "$nL~$nN~,EB74~,EB76~HH[N~HH[L~"),(60,dN "mJ~050X~050V~XG]~XG_~"),(61,dN "$q>~$q@~HH_@~HH_>~"),(62,dN "p<~XJN~XJP~"),(63,[15313,15315]),(64,[7121]),(65,dN "H~X~H$J~]~&N~%.6~,2~Vk~Y]~Q,~Sy~%V&~S}~%[e~Ya~"),(66,aN ["VFN~5dunP~>u$c~<%-$~=LUq~:W_2~$)xl<~VFc~'sh8~%#pT~>u$g~<%-(~","$@z(k~$>*1,~"]),(67,aN ["5U,~$)Vzu~$^$2~5U@~'Qvq~>S3D~$=d?e~;_;a~$@X7H~>S3@~:6mk~",";_;]~=+eN~"]),(68,dN "w~}~VG(~5Ua~=X~:g~C<~@J~:*J~6#P~:$g~6)4~l,~i:~qk~ny~"),(69,aN ["$)6~,EAL{~<|l}B~/z0t~.Qc'~2o(W~1FYf~,YMmk~.`%Ce~,]BeN~.]0L&~","F{HG~ERzU~Ip@+~HGr9~"]),(70,aN ["$,(~$,.~2o+H~1F]V~/z3e~.Qes~.`%FW~,YMp^~.]0Nt~,]BhA~F{K9~","ER}G~IpBx~HGu+~"]),(71,aN ["$.u~/z6W~.Qhf~2o.;~1F`I~.`%II~,YMsO~.]0Qf~,]Bk3~HGww~IpEi~","ES%8~F{N*~"]),(72,dN "=$~%?<~=?t8~)CD~Gb}~$n.o~C^u~$r2w~Ie&~E`}~E`y~Ie*~"),(73,dN ":2~$PjD~=?qF~G`0~E^0~C[(~Ib8~$n+}~Ib4~$r0*~E^,~"),(74,dN "Bc~)I(~Iji~Ije~Efa~Ef]~$n4R~CdX~$r8Z~Gha~"),(75,dN "?q~$r5i~Igs~$n1a~Eck~Cag~Eco~Geo~Igw~"),(76,aN ["$=.~.Qvz~<|m6:~1Fn^~F{]>~,YN&d~IpS}~,]ByG~.`%W]~ES3M~.]0`y~","HH+1~"]),(77,dN "$?{~2o?A~<|m9,~ES6>~,YN)U~HH-}~,]B|9~F{`1~.`%ZN~IpVp~.]0ck~"),(78,dN "$Bm~1FtA~.`%^A~HH0o~.]0f^~ES90~F{c#~,]C$*~IpYb~,YN,F~"),(79,dN "$E_~.`%a3~Ip]R~.]0iO~F{eo~,]C&w~ES<#~,YN/8~HH3b~"),(80,dN ":)q~>Wc*~;ckJ~$bRw~:*&~:;AT~$@]g2~$)[N_~"),(81,dN "5}w~'RCa~$@X`8~6#0~;_dP~;_dL~6#,~"),(82,dN ":$2~;cec~$=hik~$)[H{~:$B~=03T~"),(83,dN "6(Z~>Sao~6(k~6(o~>Sas~"),(84,dN "$Ss~$Sy~.]0wd~,]C51~/z[T~.R2c~Ipkh~HHAv~"),(85,dN "$Ve~.]0zU~,]C8#~F{vv~ESM)~1G-8~2oV*~"),(86,dN "$YV~$Y]~F{yh~ESOv~/zb8~.R8F~"),(87,dN "$]H~1G2w~2o[i~Ipt=~HHJK~"),(88,dN "kR~F3P~$raJ~kc~"),(89,dN "ha~hq~J4g~"),(90,dN "q6~J=<~"),(91,[6693]),(92,dN "$k]~ESa|~Iq'Q~,EB4F~"),(93,dN "$nN~,EB78~HH[Q~"),(94,dN "$q@~HH_C~"),(95,[15315])]
def d7:=fU ["~~~~~~~~~~~~~~~~2Zgpx##~~*{coU[##~~~1ii'`#$~7nAMW##~~","1ii'`#$~~*tk>9##$~~6bOV{A##~~~~~~~~~~~~$:|5G##~4X((U##~","&kxZ5##~&kxZ5##~nwmh`#$~~~"]
lemma mI:aJ 47 (aw bD 3 47 96 de cy bL aF gZ) d7=true:=by d1
def ij:=fU ["%3=ub###~~&%^1bO##~~&Ld.lW##~(dh/aA#$~~%kY&<M#$~~+i$y*A##~~~","~~~8$75]A#$~$f4STA##~~,XO5r`##~7nAMW###~~)V#b)`#$~>i-[iA##~~",")V#b)`#$~~*tk>9##$~~6bOV{A##~~~~~~~~~~~%1gXsQ##~((vmY##~","8E}`h##~o|l;###~o|l;###~nwmh`#$~~~"]
lemma mH:bh [ed,ec,eb,ea,d9,d8,d7] ij 0 47=true:=by d1
lemma nx:([(g5.toList.map Prod.fst),(g4.toList.map Prod.fst),(g3.toList.map Prod.fst),(g2.toList.map Prod.fst),(g1.toList.map Prod.fst),(g0.toList.map Prod.fst),(gZ.toList.map Prod.fst)]).flatten=List.range 96:=by rfl
lemma pc (y:Fin (4 ^ 3)->ℝ) :
   ac 3 (fun z=>(∑ i:Fin 96,∑ j:Fin 96,
     if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj de cy i.val j.val) *
       (aa 3 (bL.get [] i.val) z*aa 3 (bL.get [] j.val) z) else 0)*(fun z:Fin (4 ^ 3)->ℝ=>1 - (z ⟨1,by d1⟩) ^ 2) z) y =
   ∑ oid:Fin 47,aP ij oid.val*ac 3 (fun z=>aa 3 (aF.get [] oid.val) z*(fun z:Fin (4 ^ 3)->ℝ=>1 - (z ⟨1,by d1⟩) ^ 2) z) y:=by
 have h1:=bl (U:=de) (Y:=cy) (V2:=bL) (reps:=aF)
   (f:=(fun z:Fin (4 ^ 3)->ℝ=>1 - (z ⟨1,by d1⟩) ^ 2)) (rowIdxLists:=[(g5.toList.map Prod.fst),(g4.toList.map Prod.fst),(g3.toList.map Prod.fst),(g2.toList.map Prod.fst),(g1.toList.map Prod.fst),(g0.toList.map Prod.fst),(gZ.toList.map Prod.fst)]) (expChunks:=[ed,ec,eb,ea,d9,d8,d7])
   nx rfl (fun k hk z=>by
     s1[List.length_cons,List.length_nil] at hk;by_cases hk0:k=0
     . subst hk0;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>bH (m:=2) v hv z) bT mO z
     by_cases hk1:k=1
     . subst hk1;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>bH (m:=2) v hv z) bT mN z
     by_cases hk2:k=2
     . subst hk2;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>bH (m:=2) v hv z) bT mM z
     by_cases hk3:k=3
     . subst hk3;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>bH (m:=2) v hv z) bT mL z
     by_cases hk4:k=4
     . subst hk4;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>bH (m:=2) v hv z) bT mK z
     by_cases hk5:k=5
     . subst hk5;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>bH (m:=2) v hv z) bT mJ z
     have ab:k=6:=by o1
     subst ab;x1 au (n:=3) (nReps:=47) (r:=96) (by d1) (by d1) bu (fun v hv z=>bH (m:=2) v hv z) bT mI z)
   y
 rw[h1];a1 qj rfl;intro oid _;have ak:=a3 mH oid.val (qt _) oid.isLt;change (∑ k:Fin ([ed,ec,eb,ea,d9,d8,d7]).length,aP ([ed,ec,eb,ea,d9,d8,d7][k.val]'k.isLt) oid.val)*_ = _;rw[ak]
def gX:=bv [(0,dN "B~6~_~H#*~g~%2~$+s~*q~Vq~X<~Q2~RX~$Sc~Ra~$YF~XD~"),(1,aN ["5Pi~6~5Q*~5cn6P~SF6M~%CbJ~V;.1~(8Y.~=+a<~=mGc~:6iX~:xP$~","kGM|~<Dyy~n<E`~?9q]~"]),(2,dN ".~:~G}a~>~$f~$+J~*I~VL~Ws~Pi~R4~$S:~R9~$Xy~Wx~"),(3,aN ["5PT~5Pa~5cn6,~R`NY~$]zW~UTF=~'Qr;~=+`s~=mG>~:6i4~:xOZ~jag-~",";_7+~mU^l~>S.j~"]),(4,aN ["5dunB~5dunP~jFm,D,~$=v=/s~5dunZ~VKc;&~o~'/&~)R~*y~67yCi~","Vzfl4~$>I@a&~jG@/u:~"]),(5,aN ["5e[Ti~5dunP~lW5We)~%%EXg0~kpf}p7~%gp3Z}~%*zB8~9[&~&p:0~&.Re~","kq:&EE~%hC710~%%t]<?~lWd[:6~"]),(6,aN ["5duoi~jG@/vb~$>I@bL~67yE5~VzfmZ~.JV6L~$('8fS_~$y+SGV~$WCf{0~","5dup'~VKc<L~$=v=1?~jFm,ER~"]),(7,aN ["5e[V4~lWd[;]~%%t]=e~kq:&Fk~%hC72V~%+-eL~H#:~&<uy~'#]D~","kpf}q]~%gp3]H~%%EXhV~lW5WfN~"]),(8,dN "y~}~$$~$&~$,#}SN~$.(-_.~$+|-V,~$.%8ag~W6~W8~QR~QT~"),(9,aN ["{~}~VG,~5dS}V~h'q~g(;~&a)@~k2'~=09a~>S[X~:;<>~;_jX~;/3X~","$,wO~>(5(~$1&;~"]),(10,aN ["%F~0>tn|X~GSze~&@K~%@o~TcXC~)JZ~6WVS$~5XHHc~4SPO$~3T:<R~","j1c[~F5(~m*e+~J>o~"]),(11,dN "%D~%L~%J~$o`;:~&skEu~$lk=s~&pvHR~GJ:~GJ8~CF2~CF0~"),(12,dN "$,*~$,.~$,$e<&~$.(nDH~$+|p>_~$.%yG&~<u;D~<u;B~:%Ca~:%C_~"),(13,aN ["$,,~$,.~&[zT~&Zzz~l1]~&`)f~0wE]Of~06|Y1n~/MOA^f~.i%TPK~&}nj~","m%Zc~'&xU~j4mk~"]),(14,aN ["+*~T_NW~T^N{~*J7~TbXg~5XHNG~6WVXd~3T:B7~4SPTd~U%Bk~>#+b~","U)LV~;2=j~"]),(15,dN "+(~$pG#m~&tP,4~$mR&J~&q[.m~GOw~GOy~CKo~CKq~"),(16,aN ["%?0~%?<~&6TKR~&f=b{~%?H~g&o~T^MT~&ZyR~%>jhJH~%`R;Y:~1mi8~","$N^pqL~ijnD~:h>B~l_f(~=]6&~"]),(17,aN ["&@2~%?<~&eV{T~&7;2y~:i?D~ikoG~=^7(~l`g+~%`QTro~%>kN1o~","$N^//&~2SO_~"]),(18,aN ["%@V~&6TLy~&f=dF~:h?j~ijok~=]7M~l_gN~%`R;Za~%>jhKo~1mj_~","$N^prs~"]),(19,aN ["&AX~&eV|{~&7;4D~&Ar~h)=~T_P#~&[{|~%>kN3:~%`QTt:~$N^/0L~2SQ*~","ikpn~:i@l~l`hQ~=^8O~"]),(20,aN [")Hw~)I(~TbW@~&`(>~)I4~k0Z~$O.:h3~$O^$#[~$W@0VE~$W@r=l~inx1~",":lH/~lcop~=a?n~"]),(21,dN "*Iy~)I(~:mI1~ioy2~=b@p~ldpq~$O.|NY~$O]=<5~$y(_f7~$y'y#l~"),(22,dN ")JB~lcq:~=aA9~inyV~:lIU~$O^$%'~$O.:iY~$W@0Wl~$W@r?7~"),(23,aN ["*KD~*K^~l3)~TcYj~&a*h~$O]==[~$O.|P%~$y(_g^~$y'y%7~=bB:~ldr<~",":mJV~iozX~"]),(24,aN [".Qvw~.Qvz~/^ol,_~0>v&Kf~j0bX~G6+~m)d(~K?r~/OR$N&~6mY&C~","0yH?@&~4lCpz~"]),(25,aN [".Qvu~.Qvz~.Qv{~.Qw#~$/*sG'~??L3~$/(#I`~<JNl~5SRei~5SRel~","3OH]a~3OH]d~"])]
def d5:=fU ["~~~~~1ExY'##~~~~Cz^:v#$~~%4isXM##~~%wc3.=##~~??dpK##~~~~","[]Jbt##~~~)FBi;7##~~~~[]Jbt##~~)CSN:A#$~&in^4A#$~~+3=f*U#$~~","(&,RX-##~fzIm;`#$~~+3=f*U#$~'s&*S`##~~~~~jkl.-##~'fN2zt##~","%x3d4)#$~'+0D&j##~&fXCj?#$~"]
lemma mE:aJ 47 (aw bD 3 47 64 f2 eT cJ aF gX) d5=true:=by d1
def gW:=bv [(26,dN "3LN~3LW~3LT~%rK&e~nA|4~%oV)B~kM#m~=)[j~=)[g~:4e+~:4e(~"),(27,dN "3LP~5dUxQ~4kO|8~;.2V~$-xQ~>'4&~$2'=~>rKA~4VC[H~<&Wf~6ZI`H~"),(28,dN "1Ft>~1FtA~U$Aj~>$,c~U(KU~;3>k~04ywjA~3hrHg~.f}s-z~5oqHR~"),(29,dN "1Ft<~1FtA~$/*2ah~>Wd[~$/'=dE~;cg9~3R=Z*~3R=Z)~5VGc2~5VGc1~"),(30,dN "7V:~%qf@J~mZ8]~%nqC(~jf;:~:8np~:8nq~=-fS~=-fT~"),(31,dN "7V<~&|mh~m&[e~'%wS~j5nm~:W2R~5UUpQ~=P.>~3QGdA~"),(32,dN ">Wbw~>Wc*~'[.~(]0~>Wc4~mZ76~nAzi~??Jg~"),(33,dN "?>IB~>Wc*~%f7Jy~%74vw~$.(nC#~&tP*i~&skDO~$.(-]c~"),(34,dN ">WdB~%f7LD~%74xB~$,$e=M~$pG%8~$o`<b~$,#}Tu~"),(35,dN "?>Ji~']T~(^V~$/*2c2~%qfAq~%rK(0~$/*sHL~"),(36,dN ";ceT~;cec~kL}F~<JMD~;cem~jf9o~"),(37,dN "<IK{~;cec~&pvG-~$.%8`@~$.%yE[~&q[-F~"),(38,dN ";cf{~$lk??~$+|-WR~$+|p@+~$mR'q~"),(39,dN "<IMF~%oV*i~$/(#K*~$/'=ek~%nqDN~"),(40,dN "$Su~$Sy~:%lP~:%lN~"),(41,dN "$Sw~$Sy~/MOB+U~.i%Ty;~$-w*~;.4#~;3=E~U(L{~"),(42,dN "Ru~3T:k'~4SP}S~G4`~j0d$~j5mF~'%xz~"),(43,dN "Rs~Ct_~Cta~"),(44,[13013,13017]),(45,dN "$YZ~$Y]~>$+=~U$C4~$2%q~>'5M~"),(46,dN "XX~m&Z>~&|o3~K>K~m)eN~"),(47,[4821]),(48,dN "F3D~F3P~%70-W~%71.Y~F3]~$,v(~m%Y=~>#*;~"),(49,dN "G4F~F3P~%f3^[~%f2]Y~"),(50,dN "F4k~%70/#~%710%~"),(51,dN "G5m~%f3`'~%f2_%~j1e'~;/5%~&}p4~U%D6~"),(52,dN "J=0~J=<~j4lE~;2<C~J=H~$1$o~"),(53,dN "K>2~J=<~"),(54,[318381]),(55,dN "K?X~'&y{~U)M}~m*fQ~>(6O~"),(56,dN "ESay~ESa|~.fig5z~Iq'T~"),(57,dN "ESaw~ESa|~ESb$~ESb#~"),(58,dN "T@c~T@j~T@k~"),(59,dN "T@e~ZFw~3Q+oS~"),(60,dN "HH_@~HH_C~"),(61,dN "HH_>~HH_C~"),(62,[432853]),(63,[432855])]
def d4:=fU ["~~~~~~~~~~~~~~~~~~~$:;sFj##~~~)FBi;7##~~~~$:;sFj##~~",")CSN:A#$~~~)w$paj#$~~~F)c3yj#$~~)w$paj#$~%NfMj`##~~~~~","$egz`K##~-I9}.1##~'t>p|K#$~&LPwAt##~&1lp4z#$~"]
lemma mD:aJ 47 (aw bD 3 47 64 f2 eT cJ aF gW) d4=true:=by d1
def ig:=fU ["~~~~~1ExY'##~~~~Cz^:v#$~~%4isXM##~~%wc3.=##~~??dpK##~~~~","$sv@+`##~~~/jcSSK##~~~~$sv@+`##~~/e)zQ`#$~&in^4A#$~~","2,?WiA#$~~(&,RX-##~$/&/#7K#$~~2,?WiA#$~*CiU@A##~~~~~","%QThkU##~21f2+'##~*nOV2Q#$~*T_=E`##~)uG5|;#$~"]
lemma mC:bh [d5,d4] ig 0 47=true:=by d1
lemma nq:([(gX.toList.map Prod.fst),(gW.toList.map Prod.fst)]).flatten=List.range 64:=by rfl
lemma o8 (y:Fin (4 ^ 3)->ℝ) :
   ac 3 (fun z=>(∑ i:Fin 64,∑ j:Fin 64,
     if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj f2 eT i.val j.val) *
       (aa 3 (cJ.get [] i.val) z*aa 3 (cJ.get [] j.val) z) else 0)*(fun z:Fin (4 ^ 3)->ℝ=>1 - (z ⟨1,by d1⟩) ^ 2) z) y =
   ∑ oid:Fin 47,aP ig oid.val*ac 3 (fun z=>aa 3 (aF.get [] oid.val) z*(fun z:Fin (4 ^ 3)->ℝ=>1 - (z ⟨1,by d1⟩) ^ 2) z) y:=by
 have h1:=bl (U:=f2) (Y:=eT) (V2:=cJ) (reps:=aF)
   (f:=(fun z:Fin (4 ^ 3)->ℝ=>1 - (z ⟨1,by d1⟩) ^ 2)) (rowIdxLists:=[(gX.toList.map Prod.fst),(gW.toList.map Prod.fst)]) (expChunks:=[d5,d4])
   nq rfl (fun k hk z=>by
     s1[List.length_cons,List.length_nil] at hk;by_cases hk0:k=0
     . subst hk0;x1 au (n:=3) (nReps:=47) (r:=64) (by d1) (by d1) bu (fun v hv z=>bH (m:=2) v hv z) gd mE z
     have ab:k=1:=by o1
     subst ab;x1 au (n:=3) (nReps:=47) (r:=64) (by d1) (by d1) bu (fun v hv z=>bH (m:=2) v hv z) gd mD z)
   y
 rw[h1];a1 qj rfl;intro oid _;have ak:=a3 mC oid.val (qt _) oid.isLt;change (∑ k:Fin ([d5,d4]).length,aP ([d5,d4][k.val]'k.isLt) oid.val)*_ = _;rw[ak]
def gY:=bv [(0,[]),(1,[]),(2,aN ["2~R`NY~>3>I~UTK|~g'l~$<Q~k1W~(F=~=q|l~jb9[~:}$I~mV7#~$,w%~","E0f~$1%l~I:Q~"]),(3,aN ["$X~$]zW~m5nK~'Qwz~%@E~;O~)J1~j-d~ltPn~;_eY~j$SK~>Sb|~F4Y~","$+s1~J>E~$/|x~"]),(4,[]),(5,[]),(6,aN ["5P{~m~$T7AX~5Q5~%CbM~<,QB/v~(8Y1~W$~Yq~Q@~T2~F=5chU~<Dy|~","Gg1hHx~?9q`~"]),(7,aN ["w8F~%8~%W7D~w8[~SF6O~$neT,t~V;.3~$X&~$Zs~$RB~$U4~/$HueS~","kGN#~0MDzEv~n<Eb~"]),(8,[]),(9,[]),(10,aN [">u&*~kq:&Fk~$.)0c2~$.&;kN~$.'d9@~$.$oA]~Gfv-(O~Gfsys7~3xRfz~","V`o]C~>u&?~%osM1~Gg2p'I~Gg/9H?~"]),(11,aN ["mwU,~%hC72V~&tnIy~&qyR:~&sE|,~&pQ)H~0M.?%M~0M,0p5~T`@3E~","5y'4x~mwUA~FV`uW~0MF'$G~0MBKE=~"]),(12,[]),(13,[]),(14,aN ["Tnek~$)V|M~F?=lb~Tnf%~FB2dE~FXM9M~0MBl;A~FUXAj~/$LPIA~","$/*ouo~$/&RT>~$/'{#0~$/)GK}~"]),(15,aN ["&l5i~DlDHt~%WPD;~&l6#~%ZE;z~%q`m'~Gg/Y>C~%nkuC~F=9>LC~%rGTR~","%n+3}~%oR]o~%p{+a~"]),(16,[]),(17,[]),(18,dN ">V~&Ar~$,#LM4~*Ez~Gc6~T[SnU~C_.~V`bzf~Ie:~FcW~Ea2~Jg`~"),(19,dN "$?X~h)=~$o/4{~l-E~$.I]~3tgF/~$*ET~5xuR?~$0Ka~$-J#~$,GX~$1N+~"),(20,[]),(21,[]),(22,dN "%=i~$Qlz~$,#LJB~G`D~j02`~C[<~m).K~$o.W~IbH~$s2`~E^@~"),(23,dN "g%4~RT@|~$o/2.~$.Fk~;-^^~$*Bc~>&YI~Rq^Y~$0Ho~Rubb~$,Dg~"),(24,[]),(25,[]),(26,dN "j0k~TcYj~U'zM~Ijy~U#vE~Efq~5xrTx~Cdm~3tlPx~Ghu~"),(27,dN "(ID~&a*h~'%JK~$0QD~&|FC~$,M<~V`_}C~$*K8~T[XyC~$.O@~"),(28,[]),(29,[]),(30,dN ")GT~F>l;r~Ih,~F>h7j~Ed$~Ca{~>#]'~Gf(~;2iK~"),(31,dN "k.{~%W#oK~$0NR~%VzkC~$,JJ~$*HF~m&1)~$.LN~j5=M~"),(32,[]),(33,[]),(34,dN ">WdL~$/*2c2~%oV0S~V`R?f~kq7Utu~$l*_c~Gg2Rel~Gfukfr~"),(35,dN "mZ8N~%qfAq~FVCWz~5xes?~%h@g`a~$+{Gww~0MEebj~0M-}cp~"),(36,[]),(37,[]),(38,dN "i{RJ~T_9(G~$n}<YA~i{R`~Tt,/^~$mN&Z~lWb,bm~"),(39,dN ":y#H~3wKZ|~<,j*]C~:y#^~41>c7~$+|l>o~%%r-du~"),(40,[]),(41,[]),(42,dN ";cg*~$/'=ek~F=6N#f~F<|ZwO~$>GVq>~$nzPc~"),(43,dN "jf;,~%nqDN~/$I`{d~/$4mtM~jG>F*R~$,#<iw~"),(44,[]),(45,[]),(46,dN "lpOm~$pC#}~Vxy%u~lpP'~V{+5-~"),(47,dN "=m{k~$,$a<6~660XN~=m|%~68=hb~"),(48,[]),(49,[]),(50,dN "$+v8~j1e'~%W%@/~kw~"),(51,dN "E3m~;/5%~F>mhU~$ly~"),(52,[]),(53,[]),(54,dN "F1}~i*~'&qK~"),(55,dN "$,tH~$j,~U)EM~"),(56,[]),(57,[]),(58,dN "$0%$~m*fQ~"),(59,dN "I=X~>(6O~"),(60,[]),(61,[]),(62,[318129]),(63,[842417])]
def d6:=fU ["~~~~~~~*Mku-##~~~~~~19;l###~~~~~~~~~~~-%Aj`##~~~~~~~~~~",">JV+`#$~~5}c)##$~~~~~~~~~~~"]
lemma mG:aJ 47 (aw bD 3 47 64 gF fD cK aF gY) d6=true:=by d1
def ii:=fU ["~~~~~~~*Mku-##~~~~~~19;l###~~~~~~~~~~~-%Aj`##~~~~~~~~~~",">JV+`#$~~5}c)##$~~~~~~~~~~~"]
lemma mF:bh [d6] ii 0 47=true:=by d1
lemma ns:([(gY.toList.map Prod.fst)]).flatten=List.range 64:=by rfl
lemma pa (y:Fin (4 ^ 3)->ℝ) :
  ac 3 (fun z=>(∑ i:Fin 64,∑ j:Fin 64,
   if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj gF fD i.val j.val) *
    (aa 3 (cK.get [] i.val) z*aa 3 (cK.get [] j.val) z) else 0)*(fun z:Fin (4 ^ 3)->ℝ=>1 - (z ⟨1,by d1⟩) ^ 2) z) y =
  ∑ oid:Fin 47,aP ii oid.val*ac 3 (fun z=>aa 3 (aF.get [] oid.val) z*(fun z:Fin (4 ^ 3)->ℝ=>1 - (z ⟨1,by d1⟩) ^ 2) z) y:=by
 have h1:=bl (U:=gF) (Y:=fD) (V2:=cK) (reps:=aF)
  (f:=(fun z:Fin (4 ^ 3)->ℝ=>1 - (z ⟨1,by d1⟩) ^ 2)) (rowIdxLists:=[(gY.toList.map Prod.fst)]) (expChunks:=[d6])
  ns rfl (fun k hk z=>by
   s1[List.length_cons,List.length_nil] at hk;have ab:k=0:=by o1
   subst ab;x1 au (n:=3) (nReps:=47) (r:=64) (by d1) (by d1) bu (fun v hv z=>bH (m:=2) v hv z) ge mG z)
  y
 rw[h1];a1 qj rfl;intro oid _;have ak:=a3 mF oid.val (qt _) oid.isLt;change (∑ k:Fin ([d6]).length,aP ([d6][k.val]'k.isLt) oid.val)*_ = _;rw[ak]
def fG:=fU ["%3=ub###~~&%^1bO##~~&Ld.lW##~(UD5*=#$~~%d.8EC#$~~+G(=mI##~~","%4isXM##~~&*yKw=##~~7buNjt#$~$f4STA##~~,XO5r`##~9d9k``##~~",")V#b)`#$~KTn2>j##~~)K|B=##$~~)#r|0A#$~~){HZK`##~&in^4A#$~~","2,?WiA#$~~(&,RX-##~$/AVV@-#$~~2??<oA#$~*CiU@A##~~%1gXsQ##~","((vmY##~8E}`h##~&CSV(U##~3#d{C'##~+_IEx3#$~*T_=E`##~",")uG5|;#$~"]
lemma oK:bh [ij,ig,ii] fG 0 47=true:=by d1
def aX:List (List Nat × bA):=gB 2 7
def dX:=bv [([],af (P 12237390611208),aX,aN ["$~&~<bV~,;s~M1R~,>e~<h:~,AV~.S:~,Ok~.PH~,R]~.Xy~,UN~.V,~,X@~","0ou~,gT~0rg~,jF~0j6~,m8~0m(~,p*~/&i~-#>~/#w~-&0~/,L~-(}~/)Z~","-+o~"]),([1],af (P 25595278510284),aX,dN "&~]~VFc~5U@~=8~:F~Bw~@*~:**~6#0~:$F~6(o~kg~hu~qJ~nX~"),([1,1],af (P 67386384205560),aX,aN ["&~(~6~5P]~VF<~VGc~5Tu~5V@~<m~>8~9{~;F~BP~Cw~?_~A*~:)_~:+*~","5}e~6$0~:#{~:%F~6(H~6)o~k@~lg~hN~iu~q$~rJ~n2~oX~"]),([1,1,1],af (P 49773766998060),aX,dN "(~0~VF6~5To~<g~9u~BJ~?X~:)X~5}_~:#u~6(B~k:~hH~py~n,~"),([1,1,1,1],af (P 12457097049600),aX,aN ["(~*~,~5PR~VF2~VGX~5Tk~5V6~<c~>.~9q~;<~BF~Cm~?T~@{~:)T~:*{~","5}Z~6$&~:#q~:%<~6(>~6)e~k6~l]~hD~ik~pu~r@~n(~oN~"]),([1,1,2,2],af (P 15150428697600),aX,aN ["6~,~<b]~8~:~G}a~H$,~H%R~SNFc~=bH~%Kra~$$Ho~VC>F~TvpT~(@jD~","&t@R~VL~Ws~Y>~Ze~Pi~R4~SZ~U&~kO_6~j(5D~<M/4~;%aB~nDUu~lx-(~","?B&s~=uX&~"]),([1,1,2,3],af (P 38777749122420),aX,dN "0~8~@~H$2~B~&4~%-w~+s~VR~YD~Po~Sa~%Ug~Sc~%[J~YF~"),([1,1,8,8],af (P 26720654284800),aX,aN ["P~.~<~R`NX~VFB~>3>H~5T{~UTK{~<s~g'k~:&~$<P~BV~k1V~?e~(F<~",":)e~=q|k~5}k~jb9Z~:$&~:}$H~6(N~mV6}~kF~$,w$~hT~E0e~q*~$1%k~","n8~I:P~"]),([1,2,2],af (M 54023448490200),aX,aN ["6~<ba~<bu~5cuG@~SMG8~%Js6~VB>w~(?ju~=2r,~=tXR~:=zH~;$ao~","kN_g~<L/e~nCVJ~?A'H~"]),([1,2,3],af (P 133108999470720),aX,aN ["]~0~<ba~,C;OH~<};*w~,L_ClD{~,LMgkVc~,M56vh<~EGy[e~0i?4~","EFQ0&~/@t4~EJnY,~3^<V~EIF-H~25qV~06|fus~0We5|D~0wEj;]~","1=.9B.~.i%b3m~/.i1Ea~/MONCy~/o7yUm~E_{Fg~Gk*6~E^Rv(~FB_6~","EbpD.~J`'X~EaGsJ~I7[X~"]),([1,2,4,6],af (P 11120686395840),aX,aN ["D~<bq~<};*s~,LMgkV_~EC*bw~$ZVS*~GJ)bc~&bURq~4t|ZUP,~&RH1Is~","$A}SSv:~=JM2%N~5I6R^C.~$r7K[i<~m`E9sP~4D_L;MB~"]),([1,2,4,7],af (M 116674868348640),aX,aN ["c~2~<bc~,C;OX~<};*e~,L_ClDw~,LMgkV_~,M56vh*~0)[6~$+q30L~",".]/R~$+ofeL~2yXX~$+t(-o~1Q,u~$+rZbo~06|fuu~VZF;N_m~0wEj;_~","V[+`R%V~.i%b3o~VXx?J).~/MONC{~VY]j79:~G+F8~$,-4vN~E^uT~","$,+hON~I{CZ~$,0)sq~HRrw~$,.]Lq~"]),([1,2,8,10],af (P 18971337369600),aX,aN ["H~$'Ow4~0L~)sU>~=<~%<N~$Pry~)F:~,a(~,cu~,ZD~,^6~$n]F~F0c~","$rg2~J:N~"]),([1,2,24,27],af (P 89766815846400),aX,aN ["g~4~Rg`X~,C;O[~$(i_jy-~,dVwoOb~kgv#{W~(hm4(.E~0)[;~;$x8k1~",".]/W~;$vlD1~2yX^~;${-hS~1Q,z~;$yaAS~h,SMPt+~0X88PO~VZfK*N3~","+,Y.3#~$u&'f@%~//<3ul~VY<TjVO~$.5dKM+~G+F=~;%4:U3~E^uY~",";%2n/3~I{C`~;%7/RU~HRr|~;%5c,U~"]),([1,8,8],af (P 72889383168000),aX,aN ["P~06~GT*N~04N>~5BZ~3@V~9Fc~7D_~3Ge_~0Pkw~3CaV~0Tp$~Ud@~Sb<~","YhH~WfD~"]),([2,2],af (M 5420797300800),aX,aN ["<bV~6~<bX~,CKv2~<}*Zm~,EZ+J~<}lB8~,F@mq~SMG@~<c&~%Js>~$#IL~","VB?$~Tuq2~(?j}~&sA0~.`=}4~,YgK:~.a$dZ~,ZM2a~.]I*P~,][By~",".^/lw~,^B*D~kN_o~j'5}~<L/m~;$a{~nCVR~lw-a~?A'P~=tX_~"]),([2,2,2,2],af (P 10896019918560),aX,aN ["<bX~<b]~<bZ~,CKv(~<}*Zc~,EZ+@~<}lB.~,F@mg~SMFy~<b_~%Jrw~","$#I*~VB>]~Tupk~(?jZ~&s@i~.`=}*~,YgK0~.a$dP~,ZM2V~.]I*F~",",][Bo~.^/lm~,^B*:~kN_L~j'5Z~<L/J~;$aX~nCV0~lw->~?A'.~=tX<~"]),([2,2,2,3],af (M 46831820028840),aX,aN ["<ba~,CKv(~,CKv.~,LMe]@T~,CKv1~M+9BW~<4l7/=~$w$I,;~04a%a@~","0UGn-g~.fgpw]~/,N^D(~FE;KG-~/,N^D+~Go4[0l~0UGn-j~"]),([2,2,3,3],af (P 40472019947520),aX,aN [",CKv2~8~,CKv(~,;y~,CKv6~,M5475N~,LMe]@]~,LoLIi(~,CKv:~",";,Yon.~M+9Ba~nn&k,~<4l7/F~<US$Vm~$w$I,D~%<g6Sk~04a%aH~","1<rG}a~0UGn-o~0w/ZU:~.fgpwe~/ny88}~/,N^D0~/M6JlV~FE;KG6~","Fg#8o]~/,N^D4~/M6JlZ~Go4[0u~H4wHX@~0UGn-s~0w/ZU>~"])]
def fc:=fU ["&WDj3`pl~+ZEAY^/$~%B]&VnK$~&413PyM#~1%N6;cf$~Rn>xFM#~","<Dox{w)$~&|W>K^G#~+l{9/Gl$~F:xf285$~*{<yJn##~>uw'dxl$~","=t^ZQl#$~NoC+Z.)$~*Z'eTq5$~:ivSYBf$~Q4J@37#$~$>+.WrB5#~","$eKn:+MG$~`(3pV5##~9Qy)65##~9Qy)65##~B6}lFh`$~~~~~~)pnk)y)#~","7a2lbB5$~/bA#Gl#$~E0Zs2BY$~~=;i99G##~~~~"]
lemma oz:aJ 37 (aZ bD 3 37 aY dX) fc=true:=by d1
lemma oA:(dX.toList.all fun it=>a5 (4 ^ 3) it.1 && it.2.2.1.all fun p=>a5 (4 ^ 3) p.1)=true:=by d1
def dW:=bv [([2,2,4,4],af (P 31194560617920),aX,aN ["<}*Zm~:~<}*Zc~,CKv6~M1X~,M%+(Mc~<}*Zo~,MEmpv.~=(7dtm~;Y>T0.~","%jJvqk~$@Qg-,~<@i/${~8@Cko~%'|@|y~Y(18:~U+?u~M1i~VRig~S^r(~","'(ks~$3t4~(P9e~%[B&~<}*Zu~<EIpp&~^ds(@~%,^'m$~$$K`Og~%MDp9J~",";=8MRi~<g1^<L~"]),([2,2,4,5],af (P 5300100222480),aX,aN ["<bu~,CKv.~,M%+(Mc~,M%+(Mi~Gc4Z.Z0q~$%70n36y~GA+CJ1q$~","$F@GQ[Qk~<c$~%*}I6~&1Yc~&sA.~GAB]e}H.~$FWamL)u~$%NJ.#j(~","GcKtIJc{~"]),([2,2,8,8],af (P 10761641856000),aX,aN ["0yPi~<~0yP_~S<|H~1MP&c@~TeM,~1MPhIg~V1yk~EAV1T~Duk}@~$Yie.~","$3#Tu~GEa9]~Fyv*H~&^sm6~&7-]}~5Uz?Z~$+98~6)|o]~$-;<~3Qp7R~","$/=@~4%rgT~$1?D~UcLs:~U;bd&~4{`Jo~4Su;Z~WgV{B~W?ll.~7$jRw~","6X$Cc~"]),([2,2,16,16],af (P 52585845459840),aX,aN ["SMG@~SNFc~SMFy~,CKv:~=(7dtm~<rZ:#i~FUuko<~,F@my~^EHT~0kBT~","SMGB~SMGD~<g25pV~3`:8~0/ashqJ~'fzjA^(~G*Dp6F~18Jya.~<7-jxo~",",ZM2i~HS;/}c~/jT^iJ~<7*v&0~,^B*L~Fi?^Ni~GlZ(~(t{qBvm~","'q09Uus~H75y@i~JaQg~(sQx32.~'rY2f_V~"]),([2,2,16,17],af (M 127702716039360),aX,aN ["SMG8~,CKv1~Gc4Z.Z0q~FY0P*Y|<~0kBT~SMGF~SMGH~SMGJ~VZg}f?o~","0y{5sw~VY>&a_L~/P$17T~0+q'2Z~0+q'2]~.]wrHw~.]wrHy~"]),([2,2,24,24],af (P 30882757248000),aX,aN ["0yQ(~>~0yPa~'bD5T~1Ho?s>~;,]##F~;=94:4~<02$G(~.SR~.k@o~","+5t8c~_kqy~,EK}u~*<2jZ_~+8i0F~%cv$e~1:Q6x(~;,q/C6~;.wG[V~","F@qELR~/lU25}~;,t$:u~;.tRds~GjmJ3X~S%xo~;c=X2~)ns]Qm~S$wm~","S)|w~=gGa:~)pwgYu~S({u~"]),([2,3],af (M 11843720256060),aX,aN ["]~,CKv2~,CKv_~,LMe]A*~,CKvd~M+9C/~<4l7/p~$w$I,n~04a%aq~","0UGn.<~.fgpx2~/,N^DX~FE;KG`~/,N^D^~Go4[1C~0UGn.A~"]),([2,3,4,5],af (P 8724810296160),aX,aN [",CKv_~@~,CKv.~,<$~5dlXP~5e1M.~<}lH&~5ce'<~VZ3piv>~0g&;[o~","VXewY.i~/=-+u}~VZv?Cpo~1MOqVD~VYLF4)>~0$VapR~$/*(Je~?1,D~","$/([$e~=daD~$/'3MB~<<:D~$/%g'B~:ooD~)es4oUf4~0?1IcJ~",")erMFH<B~0?/}<J~)et^kZL:~0?4>`m~)eswBM#H~0?2r9m~"]),([2,3,8,8],af (P 118483223040000),aX,aN ["06~S<|H~04~=?g8~08~%2<~$P`6~)6D~GT}~IW&~CPu~ERy~$m|o~ER}~","$r%w~IW*~"]),([2,3,16,17],af (P 107574353510400),aX,aN [",CKvd~B~,CKv1~RV9v~$(WRpJq~S99h$&d:~jNY%Ma~kgry^4~0kBK~","Dtu)%~(nCQpg~/@tB~U)[p,A]~$-u=>>~*<?VVq~0>vpNm~gpL3eke~","gpmvN/k~U(dfMW,~V+L0o3H~goee/q4~gp+Kt@]~U':m=he~V*#7_OH~",",e0)`My~kpW0ve~,PE@gp.~6nHQ:~$FWRMC`u~knS&t@~+Nf/YJ,~4m3FT~"]),([2,4,6],af (M 100627027794720),aX,aN ["<}*[8~D~<}*Zg~,<6~M1]~,?(~<}lGq~,Au~G=CPnP~1MOqPc~Hg<aTB~","0$Vajq~FUtw$B~0g&;bT~H$n+f4~/=-+{c~ivC8~=d^T~kBow~?1/8~lk58~",":olT~n7aw~<<=8~G,h&l]~0UIlY}~Go6[^]~/n{6h}~HUa6[$~/,P[v}~","FE=Kz]~1<tFWD~"]),([2,4,7],af (P 67800924313920),aX,aN ["c~,CKv@~5d*r<~,Au~GcL4|NlX~$%Nfa'ra~GABy=&Pg~$FW}DP2R~","kq9w/a~lWdQ$R~%hC,vL~%%tR&Z~FY/2,]{s~_D64,]_~$FVdW#8B~","GAA`OSVV~"]),([2,4,10,12],af (M 16207126911360),aX,aN ["1,i9;B~F~1,i9:m~$SuVe~?QQ.~$X6{,~0g'2Z_~$VjT,~Gc4{q9I{~",",L_C*o]~_.:qD2D~$%6k+5ZX~GA+e1l4m~FXsO?=am~=%$1vx6~$F@&j^|.~","kpfW=c~jFkv}m~lW525F~5ceO2~VL#E:~%gn<W{~$=vX<y~%%Cbf{~","(xF#9J58~GA*m)V$a~*&bhB6Qi~$%6YLWHL~)`XP`5i>~_-Bi/0L~",")>O9}4tL~,LMeLf&~"]),([2,5,10,12],af (P 76534224641280),aX,aN ["e~$(y;3/g~$X6{,~<026p2~g+#T@~$[H`N~+A,H~$-F0L~bW~eI~[t~_f~","R;S_k-SX~EKUt[V{~g&;$Mli~:fN)z(QX~"]),([2,8,10],af (P 15415796309760),aX,aN ["0yQ4~H~0yPc~S<|T~>*(N~TeM8~1MPhOT~V1yw~;MAN,B~,C;dX~M++1]~","$4T_(c~<w:^ve~<4l'#H~$w$:|$~%^Mns*~5ciT_~ir:s~5ciWP~k>gV~","5ciN{~lg8:~5ciQm~n3dy~G,es[D~FE;;d(~/,NOa_~/ny(We~HU_(Jg~","Go4KRJ~0UG`P&~1<r8G,~"]),([2,10,16,24],af (M 97542076262400),aX,aN ["07jt~J~07jA~Dj,y$~gpmvoTi~TeM:~U(S^s3a~$nc<hF~.SI~4*DMN9B~",")Tn,eX~M+)3s~,e>FK_g~w<rqDue~+#j1Kc~$w$9#:~S99h$+9J~ir:u~","FY/ycZUT~/$2QM&~S99h$+3g~lg8<~$%N9NRLN~0M+b<H~U)MR@0o~","))eGV^RD~,Q,kAd{~/,NMcu~U($V;U0~)lwuzT3g~+OLY4>y~0UG^R<~"]),([2,24,27],af (P 36534539946240),aX,aN ["g~,CKvE~,e96/b1~kbfZMU~/l~.E~5O~4)~U)HAbHl~V+G8]CY~U'zE]bf~","V)yBAW=~a1~[t~fp~bW~"]),([3,5,10,12],af (P 8611252352640),aX,aN ["<UUd);~L~$(y;3/g~<UUd(d~(j[o`H$~<4nv_/~T5'Z,}~kxR$la~;$zI#s~","hdG7s~EIF'g~&8Dx&~$>0-qF(~0iDu~$qCl'R~$1E}y~w>A%tMw~<8]c+/*~","4*FjDc@~5WB<0&nc~w>A(i?w~=:<y}Nq~4*FgOey~4p17^K/c~.fiqLT~","-#e~0w1[(8~-&V~04c&;w~-)H~/M8KD8~-,:~"]),([4,6,32,34],af (P 29433223290240),aX,aN ["<US5'7~N~T$yK?R~,<@~<US5&`~FY0/AvIX~FUu*2K~GcKtI:B{~","5W89|u6y~))faF_&i~4p%gY#XH~)ly3jT`>~FUtw$D~0g&;bV~H$n+f6~","/=-+{e~Fg#,|r~1?b,^u~FE;?W=~V,V_j>.~lk5F~:olg~n7b*~0?%vvN~","4}wJpGJ~,e-;6=:~=;fZLK>~$K>+Y9F~/bc6gOh*~))pa:HBH~4p/gLhu(~","wH0T05J~"])]
def fb:=fU ["~~~~&(==;Wl$~(b$s9<Y$~.|)=[+##~T8{p@Y$~'ktPXdG#~0;HKphS#~","$>F^dzG$~%)bE@/G#~L6j`{6Y$~N3/#}.A$~%(;ZaE##~@tc[E=G#~","Km)91(Y$~AW;>0Ql$~$,.2Be<M#~l+Hw&f;$~&Jpu$i5$~3:Z<Cdl$~",";Ipf:_Y#~%4tv]Ml$~<e)j7}Y$~&>'RK)/#~BnoLxEG#~0EXA(GG#~","5#gQ,z;$~)G'Tey5$~~FxM/Z(5$~$'Q:.;UG$~NETzw.Y$~<Y55wjl$~","<Y55wjl$~~"]
lemma ox:aJ 37 (aZ bD 3 37 aY dW) fb=true:=by d1
lemma oy:(dW.toList.all fun it=>a5 (4 ^ 3) it.1 && it.2.2.1.all fun p=>a5 (4 ^ 3) p.1)=true:=by d1
def dV:=bv [([4,6,32,35],af (P 19133556160320),aX,aN ["ksALFR~<rY$|Z~kxRE[]~FY0P)t?T~E4rj}QH~$+[+T3e~R<(l&s]k~","4:n/[,u@k~VZhQBda~V,V_j>.~.%@Q><W~+M(UwhTl~R;T8K7{R~","4:m[(Q9_R~:g#53j*:~5I(j-zD~"]),([8,8],af (M 38923618793472),aX,aN ["/o~P~0yPi~S<|]~.a53V~TeM@~0yVL~V1z$~5BH~v),~3@D~x+0~9FP~z-4~","7DL~|/8~3GeL~$+9L~0Pke~$-;P~3CaD~$/=T~0Tom~$1?X~Ud.~$;Im~","Sb*~$=Kq~Yh6~$?Mu~Wf2~$AOy~"]),([8,8,8,8],af (P 3787880116608),aX,aN ["/q~/w~/u~guH~GT*2~iwL~04M}~kyP~5B>~v(e~3@:~x*i~9FF~z,m~7DB~","|.q~3GeB~$+9*~0PkZ~$-;.~3Ca:~$/=2~0Toc~$1?6~Ud$~$;IJ~Sa{~","$=KN~Yh,~$?MR~Wf(~$AOV~"]),([8,8,9,9],af (P 6056423001216),aX,aN ["$1@~R~$1,~S<|a~X)L2~0/au$wJ~WcZk~'fzm&4g~n-P~/z8{~n*_~.Qk.~","n34~2o0_~n0B~1Fbm~Wh/T~.`%Km~Wd(Z~,YMus~Wh)q~.]0T.~Wd.>~",",]BmV~n[$~F{PN~nX2~ES']~nac~IpH2~n^q~HGz@~"]),([8,8,10,10],af (P 54976775535360),aX,aN ["01K&~Du#wX~0yPk~01K.~1?41;*~Fy.$a~0?HZdV~FJ+O_~+.Yu~EAU1y~","$[62{~WcaN~FE(_J~GE`:&~&`@;(~%[miV~5U29s~U:u^>~7+9my~Tgs.<~","3Q(1k~W?$fF~5'/eq~Vk}6D~Tbp=(~UcKs_~4},ta~3yYG4~VfzE0~WgU{g~","7&6|i~5}dO<~"]),([8,8,11,11],af (P 53170222694400),aX,aN ["&3D~T~&30~S<|_~%]3T:~'fzkXd(~&^rgw~0/avLH.~w)w~RaBm~R^>@~","v*@~&p%c~UY>X~UV:,~&o&,~3y^q:~,YOww~4{_nD~.`'Mq~5}hs_~,]DoZ~","7$i|0~.]2V2~;=c0~k'|&~k$wT~;<cT~>6^w~m{wm~mxs@~>5_@~"]),([8,9,10,11],af (M 13521500294400),aX,aN ["$26O[~V~$b&){~S<|c~%q6`c~TeMJ~$,r0Qci~,Lf`/l{~;MAN,D~nmqXL~","M++1_~Rg.:.i~<w:^vg~4r=%:eD~w={'j7Z~T5'Iy0~%%Cffs~0,+K&<~","%gn@^V~0nVMFm~5ciO*~.^509{~$(O8f<T~/Da2ZP~G,es[F~<73QuD]~","))pa8<-*~_EQ_^k~HU_(Ji~=;fX<@,~)m)]TBR0~`oJoM2~"]),([8,10,12,14],af (P 2472261523200),aX,aN ["0>EiTT~X~0>uX.w~S<|e~1?41;0~TeMH~0?HZd]~V1z,~FXs`HNFD~",",LoL9VH~=$LlOeL~_-dOw'R~Gc4IOnBX~GA+2lC$<~$F@6soaa~$%6{4DH(~","Gc4{q}M&~GA+e2P)o~FXt6j^YB~,MEnFeP~$F@i:#i<~$%7QUQPL~","=%$2_uX~_.:r)8L~GA*m)X(0~Gc4(i$?R~$%6YLYF8~$F?q1%d>~_-Bi13w~","=$,)apZ~,LMeNcm~FXs>a`QR~"]),([8,10,13,15],af (P 4033799481600),aX,aN ["&6@Wd~Z~&f02(~,Lf]:oX~%B40a~TeMF~$sbPvlo~V1z*~$@%Gp}0~","%<g&B0~4+L_sV8~/bXF|s2X~$>VNa>0~4po,*{a~$w$:|&~/bVy(cNX~","$FX'ToF*~G/Qq%T~$FX'ToHw~FF(MK}~$FX'To@F~HXMugZ~$FX'ToC8~","GoyiCa~/bd`^Q:m~4p1V+ToX~+bDn`Hy~$K>)K).~/bc6eAVm~5WBZU;g<~",",d%'br&~$Ip0;E.~"])]
def fa:=fU ["~.FENh{86~$,jeoHzl~~%DnI74)$~$;&bEi,6~~~~KPRWR%##~%=tefHr$~","0kEEIR5$~[/wJHW`$~FVVUo5#$~>v*$M#$~FcP*Q##~~%N=[.f#$~~",")B=$A3##~*gOX>u5$~&'z%='##~AC,2#9fG~KTY#KzH~$Vj{49l$~","&ea'*%#$~H6JBz##~'GG(r###~~$Y$/I|l$~~e.QDI##~.5*{%uY$~","%ixPWW##~/l,,LtG$~~&5%;q{Y#~"]
lemma ov:aJ 37 (aZ bD 3 37 aY dV) fa=true:=by d1
lemma ow:(dV.toList.all fun it=>a5 (4 ^ 3) it.1 && it.2.2.1.all fun p=>a5 (4 ^ 3) p.1)=true:=by d1
def dU:=bv [([],af (P 52160661504000),ao,[1,3]),([1],af (P 0),ao,[]),([1,1],af (P 72447700147200),ao,[3,5]),([1,1,1],af (P 0),ao,[]),([1,1,1,1],af (P 82828419609600),ao,[5,7]),([1,1,2,2],af (M 132958273996800),ao,[19,9]),([1,1,2,3],af (P 0),ao,[]),([1,1,8,8],af (M 64868980377600),ao,[45,11]),([1,2,2],af (P 0),ao,[]),([1,2,3],af (P 200900339942400),ao,[57,13]),([1,2,4,6],af (P 0),ao,[]),([1,2,4,7],af (P 52553268633600),ao,[63,15]),([1,2,8,10],af (P 0),ao,[]),([1,2,24,27],af (P 73856879308800),ao,[67,17]),([1,8,8],af (P 0),ao,[]),([2,2],af (M 495012155904000),ao,[208131,19]),([2,2,2,2],af (P 41504182272000),ao,dN "<bX~<b]~"),([2,2,2,3],af (P 0),ao,[]),([2,2,3,3],af (P 229447318464000),ao,dN ",CKv2~8~"),([2,2,4,4],af (P 543200007168000),ao,dN "<}*Zm~:~"),([2,2,4,5],af (P 0),ao,[]),([2,2,8,8],af (M 157042851840000),ao,dN "0yPi~<~"),([2,2,16,16],af (P 969833088000000),ao,dN "SMG@~SNFc~"),([2,2,16,17],af (P 0),ao,[]),([2,2,24,24],af (M 154378732032000),ao,dN "0yQ(~>~"),([2,3],af (P 0),ao,[]),([2,3,4,5],af (M 143722252800000),ao,dN ",CKv_~@~"),([2,3,8,8],af (P 0),ao,[]),([2,3,16,17],af (P 166717813248000),ao,dN ",CKvd~B~"),([2,4,6],af (M 90299639808000),ao,dN "<}*[8~D~"),([2,4,7],af (P 0),ao,[]),([2,4,10,12],af (M 361198559232000),ao,dN "1,i9;B~F~"),([2,5,10,12],af (P 0),ao,[]),([2,8,10],af (P 120399519744000),ao,dN "0yQ4~H~"),([2,10,16,24],af (M 2447438063616000),ao,[9645380,39]),([2,24,27],af (P 0),ao,[]),([3,5,10,12],af (M 366246365184000),ao,dN "<UUd);~L~"),([4,6,32,34],af (P 176112340992000),ao,dN "<US5'7~N~"),([4,6,32,35],af (P 0),ao,[]),([8,8],af (P 51749358796800),ao,[1155,45]),([8,8,8,8],af (P 1346081587200),ao,[1157,1163]),([8,8,9,9],af (P 5683455590400),ao,[9389,47]),([8,8,10,10],af (P 80390983680000),ao,dN "01K&~Du#wX~"),([8,8,11,11],af (P 382829342515200),ao,[25773,49]),([8,9,10,11],af (M 207109608652800),ao,[76702916,51]),([8,10,12,14],af (P 180599279616000),ao,dN "0>EiTT~X~"),([8,10,13,15],af (M 165119341363200),ao,dN "&6@Wd~Z~")]
def e9:=fU ["%3=ub###~4al[tt#$~%7@IN%##~&Ld.lW#$~&n2_Rz##~%_(?Uh##~","+G(=mI#$~%4isXM#$~&*yKw=#$~O8m28n##~,XO5r`#$~9d9k``#$~","D|mN8-#$~&+Jj7K##~)#r|0A##~){HZK`#$~&in^4A##~2,?WiA##~","(&,RX-#$~$/AVV@-##~2??<oA##~*CiU@A#$~PM)yjd##~8E}`h#$~","3#d{C'#$~+_IEx3##~*T_=E`#$~)uG5|;##~,_A365##~~~.ChExS#$~~","$B{Mf73##~~~~"]
lemma os:aJ 37 (aZ bD 3 37 aY dU) e9=true:=by d1
lemma ot:(dU.toList.all fun it=>a5 (4 ^ 3) it.1 && it.2.2.1.all fun p=>a5 (4 ^ 3) p.1)=true:=by d1
def bb:IdxTree (List (List Nat × Bool)) :=
 N (N (L my) (L (e6 3))) (N (L (mx 3)) (L []))
def aR :=
 N (N (L []) (L [1,2,3])) (N (L [1,1]) (L []))
def cT :=
 N (N (L 1) (L 315)) (N (L 63) (L 0))
def fx:=aN ["~G/~0'~5~3~9~7~37~0C~33~0G~U~S~Y~W~5;`5~)Xr-~,lj~+kh~.nn~","-ml~+5O=~)h%I~+3M9~)j'M~<}/~;|-~?$3~>#1~5;S_~)Y9*~,a8~+1c~",".c<~-3g~+5Cg~)hGF~+3Ac~)jIJ~<qX~;B(~>s]~=D,~+6.E~+4,A~)h_Q~",")jaU~,Ip~.Kt~+Hn~-Jr~=-d~?/h~<,b~>.f~,2g~.c>~+1e~-b<~+5r<~","+3Ae~)hGH~)ivy~<qZ~>E0~;pX~=D.~,ln~-mp~.@C~+==~<N`~=Ob~?$7~",";|1~+5}p~)jU%~+3M=~)h%M~,a<~-3k~+`:~.4m~+5r>~)iv{~)hGJ~+3Ag~","<C.~=r_~;B,~>sa~"]
lemma kv:(a9 3 0 8).length=91:=by d1
lemma kn:aA (4 ^ 3) (a9 3 0 8)=true:=by d1
lemma jI:aI bD 3 false [1,2,3] false (a9 3 0 8) fx=true:=by d1
def fw:=aN ["/u~.N~2g~1@~.S@~,Oq~.PN~,Rc~F_~E8~IP~H*~/t~.M~2f~1?~.S?~,Op~",".PM~,Rb~F^~E7~IO~H)~0]~/6~3N~2(~.SB~,Os~.PP~,Re~GF~E{~J8~Hm~","0[~/5~3M~2'~.SA~,Or~.PO~,Rd~GE~Ez~J7~Hl~/y~.R~2k~1D~.T*~,PZ~",".Q8~,SL~GH~E}~J:~Ho~/x~.Q~2j~1C~.T)~,PY~.Q7~,SK~GG~E|~J9~Hn~","0a~/:~3R~2,~.T,~,P]~.Q:~,SN~Fe~E>~IV~H0~0`~/9~3Q~2+~.T+~,P[~",".Q9~,SM~Fd~E=~IU~H/~"]
lemma ku:(a9 3 8 8).length=96:=by d1
lemma km:aA (4 ^ 3) (a9 3 8 8)=true:=by d1
lemma jH:aI bD 3 false [1,2,3] false (a9 3 8 8) fw=true:=by d1
def fv:=aN ["+5EA~<D`~+3C=~>Fd~)hH|~;r1~)jK%~=t5~+5Cu~<qg~+3Aq~>sk~)hGT~",";B6~)jIX~=D:~+5E?~;C[~+3C;~=E`~)hHz~<s1~)jK#~>u5~+5Cw~;pg~","+3As~=rk~)hGV~<C:~)jIZ~>E>~)gvQ~=Ef~)ixU~;Cb~+5st~>u;~+3qp~","<s7~)gu*~=rm~)iw.~;pi~+5rL~>E@~+3pH~<C<~)gvO~>Ff~)ixS~<Db~","+5sr~=t7~+3qn~;r3~)gu,~>sq~)iw0~<qm~+5rN~=D@~+3pJ~;B<~"]
lemma kt:(a9 3 16 8).length=64:=by d1
lemma kl:aA (4 ^ 3) (a9 3 16 8)=true:=by d1
lemma jG:aI bD 3 false [1,2,3] false (a9 3 16 8) fv=true:=by d1
def fu:=aN [".SP~,Pg~.P_~,SX~GT~EH~JF~H:~.SO~,Pf~.P^~,SW~GS~EG~JE~H9~.SR~",",Pi~.Pa~,SZ~F0~Fq~H}~Ic~.SQ~,Ph~.P`~,SY~F/~Fp~H|~Ib~.T:~,P*~",".QH~,Rw~Ie~I$~Fs~F2~.T9~,P)~.QG~,Rv~Id~I#~Fr~F1~.T<~,P,~.QJ~",",Ry~H@~JL~EN~GZ~.T;~,P+~.QI~,Rx~H?~JK~EM~GY~"]
lemma ks:(a9 3 24 8).length=64:=by d1
lemma kk:aA (4 ^ 3) (a9 3 24 8)=true:=by d1
lemma jF:aI bD 3 false [1,2,3] false (a9 3 24 8) fu=true:=by d1
def ft:List Nat:=[]
lemma kr:(a9 3 32 8).length=0:=by d1
lemma kj:aA (4 ^ 3) (a9 3 32 8)=true:=by d1
lemma jE:aI bD 3 false [1,2,3] false (a9 3 32 8) ft=true:=by d1
def fs:List Nat:=[]
lemma kq:(a9 3 40 8).length=0:=by d1
lemma ki:aA (4 ^ 3) (a9 3 40 8)=true:=by d1
lemma jD:aI bD 3 false [1,2,3] false (a9 3 40 8) fs=true:=by d1
def fr:List Nat:=[]
lemma kp:(a9 3 48 8).length=0:=by d1
lemma kh:aA (4 ^ 3) (a9 3 48 8)=true:=by d1
lemma jC:aI bD 3 false [1,2,3] false (a9 3 48 8) fr=true:=by d1
def fq:List Nat:=[]
lemma ko:(a9 3 56 8).length=0:=by d1
lemma kg:aA (4 ^ 3) (a9 3 56 8)=true:=by d1
lemma jB:aI bD 3 false [1,2,3] false (a9 3 56 8) fq=true:=by d1
def dT :=
 N (N (L [0]) (L (fx ++ fw ++ fv ++ fu ++ ft ++ fs ++ fr ++ fq))) (N (L (aN ["~5)~)R~@^~)T~5-~)V~,~+~.~-~0~/~2~1~+-~)a~++~)c~+1~)e~+/~)g~","<~;~>~=~@~?~B~A~,f~)q~,h~)s~,b~)u~,d~)w~L~K~N~M~P~O~R~Q~+M~","*&~+K~*(~+Q~**~+O~*,~]~[~_~^~a~`~c~b~"])) (L []))
lemma k6:(bb.get [] 0).length=cT.get 0 0:=by d1
lemma k3:aA (4 ^ 3) (bb.get [] 0)=true:=by d1
lemma ky:aI bD 3 false (aR.get [] 0) false (bb.get [] 0) (dT.get [] 0)=true:=by d1
lemma k5:(bb.get [] 1).length=cT.get 0 1:=by d1
lemma k0:aA (4 ^ 3) (bb.get [] 1)=true:=by d1
lemma kx:aI bD 3 false (aR.get [] 1) false (bb.get [] 1) (dT.get [] 1)=true:=by d1
lemma k4:(bb.get [] 2).length=cT.get 0 2:=by
 change (e6 3).length=315;rw[dt];s1[si,kv,ku,kt,ks,kr,kq,kp,ko]
lemma kZ:aA (4 ^ 3) (bb.get [] 2)=true:=by
 change aA (4 ^ 3) (e6 3)=true;rw[dt];x1 bf (bf (bf (bf (bf (bf (bf (kn) km) kl) kk) kj) ki) kh) kg
lemma kw:aI bD 3 false (aR.get [] 2) false (bb.get [] 2) (dT.get [] 2)=true:=by
 change aI bD 3 false [1,2,3] false (e6 3) (fx ++ fw ++ fv ++ fu ++ ft ++ fs ++ fr ++ fq)=true;rw[dt];x1 bq (bq (bq (bq (bq (bq (bq (jI) jH) jG) jF) jE) jD) jC) jB
def cW:=bv [(aR.get [] 0,am 1 (aj a7 a4 0 0),al (bb.get [] 0),[1]),(aR.get [] 1,am 126 (aj a7 a4 0 1),al (bb.get [] 0),[3]),(aR.get [] 2,am 630 (aj a7 a4 0 2),al (bb.get [] 0),[57]),(aR.get [] 1,am 63 (aj a7 a4 1 1),al (bb.get [] 1),aN ["(~6~5P]~VF<~VGc~5Tu~5V@~P~$w~$(k~'i~$+]~*Z~$.N~-L~<m~>8~9{~",";F~BP~Cw~?_~A*~$<c~;a~$?T~>R~$BF~AD~$E8~D6~:)_~:+*~5}e~6$0~",":#{~:%F~6(H~6)o~$SL~RJ~$V>~U<~$Y0~X.~$[}~Z{~k@~lg~hN~iu~q$~","rJ~n2~oX~$k6~j4~$n(~m&~$pu~os~$sg~re~"]),(aR.get [] 2,am 630 (aj a7 a4 1 2),al (bb.get [] 1),aN ["0~<ba~,C;OH~<};*w~,L_ClD{~,LMgkVc~,M56vh<~06~$/m~gxT~&4c~","i}J~(9X~l'@~*>N~EGy[e~0i?4~EFQ0&~/@t4~EJnY,~3^<V~EIF-H~25qV~","EH&cN~$a99]~_49q~01dH~GL0q:~&eCGH~%c>G]~FJ+n]~06|fus~0We5|D~","0wEj;]~1=.9B.~.i%b3m~/.i1Ea~/MONCy~/o7yUm~$+gs~E$&~$-li~G(w~","$/q_~I-m~$1vT~K2c~E_{Fg~Gk*6~E^Rv(~FB_6~EbpD.~J`'X~EaGsJ~","I7[X~Uixwc~5'0Mq~4%+N*~Tgsu*~Wn(*N~7+:[]~6)5[q~Vl#'q~"])]
def dE:=fU ["8`l$}05~%W$bPh>Z~.j>Cwxl~~~~$(pvMlY#~~~&wJ-{|;#~~~~~~~","':H_u7G#~~4&`_YuY#~~~~'3}ecp0Y~~~~~~%40?-HG$~~~~~~~~~"]
lemma mh:aJ 37 (aZ bD 3 37 aY cW) dE=true:=by d1
lemma mi:(cW.toList.all fun it=>a5 (4 ^ 3) it.1 && it.2.2.1.all fun p=>a5 (4 ^ 3) p.1)=true:=by d1
def cu:=bv [(aR.get [] 2,am 315 (aj a7 a4 2 2),al (a9 3 0 8),aN ["8~@~H$2~B~&4~%-w~+s~VR~YD~Po~Sa~%Ug~Sc~%[J~YF~<bq~5d[.c~","$'Ow4~%Js0~$*Dns~(?jo~=2r(~>Z?u~:=zD~;fH6~$>Q3c~<L/_~$AF+F~","?A'B~,C;OX~,LoL9BJ~,C;O[~nmqDL~So?]45~%<g&.0~04`p:k~0w/J/]~",".fg`Q,~/M6:Ey~_$jqL%~/M6:E{~`Md&5d~0w/J/_~_~%*~$(y~'w~SNG*~","=bk~%Ks(~$$I6~SF6D~%CbB~w8P~5Q*~;VbmMw~5d].]~$=v$Ju~VKIV(~","U&17~'#]4~VMZ)~(K+&~=%Z3?O~%gnE<L~%%CkG[~<>0XJ]~H$P~$.fw~","SXdk~%V4i~=%Z;P5~<>0a[C~%gnMM2~%%CsX@~=%[ZiA~%gomf?~%%E7qL~","<>2%tN~;Vbe=7~$=uw:4~VKAEB~5dSxx~U&4)~'#`&~VM]v~(K-s~=%[cz'~","<>2.*5~%gouw$~%%E@'2~"])]
def dI:=fU ["~~~~~~~~~~*I46V5#~~~~$N]Jv8Y#~$|3X6^l#~~~~~~~~~~~~~~","&zD3J>Y#~~~~~~~~"]
lemma mr:aJ 37 (aZ bD 3 37 aY cu) dI=true:=by d1
lemma ms:(cu.toList.all fun it=>a5 (4 ^ 3) it.1 && it.2.2.1.all fun p=>a5 (4 ^ 3) p.1)=true:=by d1
def ct:=bv [(aR.get [] 2,am 315 (aj a7 a4 2 2),al (a9 3 8 8),aN ["a~&R~%.:~,6~Vq~Yc~Q2~T$~%V*~T&~%[i~Ye~%,~$'T~fpa~$-8~$Ws~","$Ze~$R4~$U&~g=P~$U(~gC4~$Zg~flH~$(|~&Zik~(2h~hAB~hD4~h;_~","h>P~:hVJ~Dx5~=]Sm~I&|~%*#~'y~T^=n~iu2~&Yw~&]i~&T8~&W*~ik+M~","$+_Z~l`(p~$/iF~$+m~in(~T^<F~isg~jDm~jG_~j?/~jA|~T^f]~jA}~","T^lA~jGb~*k~(+]~&ZhD~(1@~(^G~(a9~(Wc~(ZT~&[6[~(ZW~&[<>~(a:~","&Zd,~(-)~fr,~$.`~lFq~lIc~lA3~lD%~l_|f~$/b<~ik/e~$+ct~T^8/~","ioN~%/b~-]~*`K~*c=~*Yg~*]X~=]Ld~Hzq~:hZc~D|M~"])]
def dH:=dS "~~~~~~~~~~~~~~~~~~~~~~~~~~~~~%]W-z5G#~(<18vGl#~~~~~~~"
lemma mo:aJ 37 (aZ bD 3 37 aY ct) dH=true:=by d1
lemma mq:(ct.toList.all fun it=>a5 (4 ^ 3) it.1 && it.2.2.1.all fun p=>a5 (4 ^ 3) p.1)=true:=by d1
def cr:=bv [(aR.get [] 2,am 315 (aj a7 a4 2 2),al (a9 3 16 8),aN ["EU(rN~EVP@@~ER3zk~ES[H]~$S]~RZ~$Y@~X>~=3q}~>[?o~:>z>~;gH0~",":h(w~ijWz~=[{Z~l_O^~$n;J(~$ocsu~$kFRD~$ln|6~$+/a~DH:~$/3i~","HLB~l6F$~m^oq~iAN@~jix2~DIb~$+1,~HMj~$/54~GYta}~G[A/o~GW$j?~","GXL81~l_Su~=]$s~ij]7~:h-5~FWo]y~FY<+k~FTzf;~FVG4-~ij^^~:h.Z~","l_U@~=]&?~&s,9W~&tScI~&p7As~&q_ke~$/9M~HR'~$+5D~DMy~%q'5S~","%rN_E~%n2=o~%oYga~$+6l~DOD~$/:s~HSM~"])]
def dG:=dS "~~~~~~~~~~~~~~~~~~~~~~~~~~~~~%]W-z5G#~%]W-z5G#~~~~~~~"
lemma mm:aJ 37 (aZ bD 3 37 aY cr) dG=true:=by d1
lemma mn:(cr.toList.all fun it=>a5 (4 ^ 3) it.1 && it.2.2.1.all fun p=>a5 (4 ^ 3) p.1)=true:=by d1
def cq:=bv [(aR.get [] 2,am 315 (aj a7 a4 2 2),al (a9 3 24 8),aN ["ET{ai~EVH/[~ER+j*~ESS7x~ik*&~UL~l`'H~[0~$n39B~$oZc4~$k>A_~","$lfkP~:hU$~$VO~=]RF~$]3~l.5>~mU_0~i9=Z~jagL~$+^4~%WQ~$/g{~","%^5~=+a<~>S//~:6iX~;_7K~Dvi~g>w~I%T~gDZ~GYlP<~G[8z.~GVwXY~","GXD'K~:h]/~jF:~=]N.~j@W~&s$(r~&tKQc~&p/12~&qVZ%~ik10~(_o~","l`#1~(Y1~%pz$m~%rFM`~%n*-/~%oQU{~D}t~T^jv~H|<~T^e6~FWgL9~","FY3v+~FTrTT~FV?#F~$+e>~&[:t~$/cd~&[54~"]),(aR.get [] 2,am 315 (aj a7 a4 2 2),al (a9 3 32 8),[]),(aR.get [] 2,am 315 (aj a7 a4 2 2),al (a9 3 40 8),[]),(aR.get [] 2,am 315 (aj a7 a4 2 2),al (a9 3 48 8),[]),(aR.get [] 2,am 315 (aj a7 a4 2 2),al (a9 3 56 8),[])]
def dF:=dS "~~~~~~~~~~~~~~~~~~~~~~~~~~~~~%]W-z5G#~%]W-z5G#~~~~~~~"
lemma mj:aJ 37 (aZ bD 3 37 aY cq) dF=true:=by d1
lemma ml:(cq.toList.all fun it=>a5 (4 ^ 3) it.1 && it.2.2.1.all fun p=>a5 (4 ^ 3) p.1)=true:=by d1
def ap:IdxTree (List (List Nat × Bool)) :=
 N (N (N (L iV) (L (gA 3))) (N (L iU) (L (cQ 3)))) (N (N (L (jK 3)) (L (id 3))) (N (L (gz 3)) (L [])))
def aq :=
 N (N (N (L [1]) (L [1,8,8])) (N (L [1,1,1]) (L [2,25,26]))) (N (N (L [2,3]) (L [2,4,7])) (N (L [1,2,2]) (L [])))
def b5 :=
 N (N (N (L 1) (L 32)) (N (L 1) (L 240))) (N (N (L 15) (L 60)) (N (L 30) (L 0)))
def fp:List Nat:=[]
lemma j8:(aH 3 0 8).length=0:=by d1
lemma jZ:aA (4 ^ 3) (aH 3 0 8)=true:=by d1
lemma jA:aI bD 3 true [2,25,26] false (aH 3 0 8) fp=true:=by d1
def fo:=aN ["$1&~VMi~&3.~$]~4~'R~T>~V9q~4Ag~T7i~6Co~;g~iR~>]~lH~DQg~6-(~","FSo~R0~u~U&~&k~5t0~TcL~3r(~VeT~j:~;$~m0~=u~^V~4+$~R-~v~U#~","&l~^s~%ck~^w~%cg~j7~;%~m-~=v~0(~TKe~$Y~5~'O~T?~0D~F)P~0H~","F)L~;d~iS~>Y~lI~&3*~$a~8~'N~T:~5t+~TcO~3r+~VeO~j=~;'~m+~=p~","FSk~R4~y~T}~&g~V9l~4Aj~T7l~6Cj~;j~iU~>W~lC~R1~z~Tz~&h~%`z~","ab~%`v~af~;i~iX~>V~lF~$^~9~'K~T;~F&`~33~F&[~37~j<~;*~m*~=s~"]
lemma js:(aH 3 8 4).length=58:=by d1
lemma jr:(aH 3 12 4).length=50:=by d1
lemma j7:(aH 3 8 8).length=108:=by rw[jk 8,si,js,jr]
lemma jY:aA (4 ^ 3) (aH 3 8 8)=true:=by d1
lemma jz:aI bD 3 true [2,25,26] false (aH 3 8 8) fo=true:=by d1
def fn:List Nat:=[]
lemma j6:(aH 3 16 8).length=0:=by d1
lemma jX:aA (4 ^ 3) (aH 3 16 8)=true:=by d1
lemma jy:aI bD 3 true [2,25,26] false (aH 3 16 8) fn=true:=by d1
def fm:=aN ["$~&J6~%`Y~$<~$9~$@~$=~4DZ~3o7~6FZ~5q?~~Fkw~F&?~V~S~Z~W~Tf@~","T4x~Vh@~V7%~DQj~Dis~RN~RO~RR~RS~DR+~DT{~DR/~DTw~$1)~$H2~${~","$|~%$~%%~$1E~$4:~$1I~$46~(~'1~'0~'-~',~Tf;~T4}~VhC~V6}~i~T`~","T_~T[~TZ~4DU~3o<~6F^~5q<~UC~UF~U?~UB~FT4~FVz~FT0~FW#~'p~'s~","'l~'o~&3N~&69~&3J~&6=~"]
lemma j5:(aH 3 24 8).length=76:=by d1
lemma jW:aA (4 ^ 3) (aH 3 24 8)=true:=by d1
lemma jx:aI bD 3 true [2,25,26] false (aH 3 24 8) fm=true:=by d1
def fk:List Nat:=[]
lemma j4:(aH 3 32 8).length=0:=by d1
lemma jV:aA (4 ^ 3) (aH 3 32 8)=true:=by d1
lemma jw:aI bD 3 true [2,25,26] false (aH 3 32 8) fk=true:=by d1
def fj:=aN ["4AF~%wb~Ve3~;F~i2~lj~=S~Tc,~F=G~6CM~iu~:_~>;~l'~3nv~u^~ir~",":`~>:~l*~T4[~G/~;C~i3~li~=V~6CJ~ix~:b~>8~l$~Ve0~;I~i5~lg~=P~",";H~i8~ld~=Q~iw~:e~>5~l%~"]
lemma j3:(aH 3 40 8).length=44:=by d1
lemma jU:aA (4 ^ 3) (aH 3 40 8)=true:=by d1
lemma jv:aI bD 3 true [2,25,26] false (aH 3 40 8) fj=true:=by d1
def fi:List Nat:=[]
lemma j2:(aH 3 48 8).length=0:=by d1
lemma jT:aA (4 ^ 3) (aH 3 48 8)=true:=by d1
lemma ju:aI bD 3 true [2,25,26] false (aH 3 48 8) fi=true:=by d1
def fh:=dN "D~V|;~V6a~$*~6ZU~5p{~Tc0~Tz7~4AJ~4XQ~H~$.~"
lemma j1:(aH 3 56 8).length=12:=by d1
lemma jS:aA (4 ^ 3) (aH 3 56 8)=true:=by d1
lemma jt:aI bD 3 true [2,25,26] false (aH 3 56 8) fh=true:=by d1
def cg :=
 N (N (N (L [0]) (L (aN ["~$~g~&~i~(~k~*~u~4~w~6~y~8~{~:~$*~D~$,~F~$.~H~$0~J~$:~T~$<~","V~$>~X~$@~Z~"]))) (N (L [0]) (L (fp ++ fo ++ fn ++ fm ++ fk ++ fj ++ fi ++ fh)))) (N (N (L (dN "~G/~0'~5~3~9~7~37~0C~33~0G~U~S~Y~W~")) (L (aN ["~=$~G~H~C~D~0$~00xR~5BH~5pw~3@D~3ns~6ZU~7.)~4XQ~5,%~6ZV~7.*~","5,&~4XR~6CM~6q|~3@G~3nv~6CN~6q}~3nw~3@H~<l~=Q~9z~:`~<m~=R~","9{~:a~<j~=O~9x~:^~<k~=P~9y~:_~>;~>|~;I~</~><~>}~;J~<0~>9~>z~",";G~<-~>:~>{~;H~<.~"]))) (N (L (aN ["~0$~G/~G0~0'~0(~5~6~3~4~9~:~7~8~37~38~0C~0D~33~34~0G~0H~U~V~","S~T~Y~Z~W~X~"])) (L [])))
lemma kX:(ap.get [] 0).length=b5.get 0 0:=by d1
lemma kQ:aA (4 ^ 3) (ap.get [] 0)=true:=by d1
lemma kf:aI bD 3 true (aq.get [] 0) false (ap.get [] 0) (cg.get [] 0)=true:=by d1
lemma kW:(ap.get [] 1).length=b5.get 0 1:=by d1
lemma kP:aA (4 ^ 3) (ap.get [] 1)=true:=by d1
lemma ke:aI bD 3 true (aq.get [] 1) false (ap.get [] 1) (cg.get [] 1)=true:=by d1
lemma kV:(ap.get [] 2).length=b5.get 0 2:=by d1
lemma kO:aA (4 ^ 3) (ap.get [] 2)=true:=by d1
lemma kd:aI bD 3 true (aq.get [] 2) false (ap.get [] 2) (cg.get [] 2)=true:=by d1
lemma kU:(ap.get [] 3).length=b5.get 0 3:=by d1
lemma kN:aA (4 ^ 3) (ap.get [] 3)=true:=by d1
lemma kc:aI bD 3 true (aq.get [] 3) false (ap.get [] 3) (cg.get [] 3)=true:=by d1
lemma kT:(ap.get [] 4).length=b5.get 0 4:=by d1
lemma kM:aA (4 ^ 3) (ap.get [] 4)=true:=by d1
lemma kb:aI bD 3 true (aq.get [] 4) false (ap.get [] 4) (cg.get [] 4)=true:=by d1
lemma kS:(ap.get [] 5).length=b5.get 0 5:=by d1
lemma kL:aA (4 ^ 3) (ap.get [] 5)=true:=by d1
lemma ka:aI bD 3 true (aq.get [] 5) false (ap.get [] 5) (cg.get [] 5)=true:=by d1
lemma kR:(ap.get [] 6).length=b5.get 0 6:=by
 change (cQ 3).length=240;rw[cX];s1[si,j8,j7,j6,j5,j4,j3,j2,j1]
lemma kK:aA (4 ^ 3) (ap.get [] 6)=true:=by
 change aA (4 ^ 3) (cQ 3)=true;rw[cX];x1 bf (bf (bf (bf (bf (bf (bf (jZ) jY) jX) jW) jV) jU) jT) jS
lemma j9:aI bD 3 true (aq.get [] 6) false (ap.get [] 6) (cg.get [] 6)=true:=by
 change aI bD 3 true [2,25,26] false (cQ 3) (fp ++ fo ++ fn ++ fm ++ fk ++ fj ++ fi ++ fh)=true;rw[cX];x1 bq (bq (bq (bq (bq (bq (bq (jA) jz) jy) jx) jw) jv) ju) jt
def cV:=bv [(aq.get [] 0,am 1 (aj aC aB 0 0),al (ap.get [] 0),[3]),(aq.get [] 1,am 30 (aj aC aB 0 1),al (ap.get [] 0),[57]),(aq.get [] 2,am 2 (aj aC aB 0 2),al (ap.get [] 0),[5]),(aq.get [] 3,am 60 (aj aC aB 0 3),al (ap.get [] 0),[19]),(aq.get [] 4,am 64 (aj aC aB 0 4),al (ap.get [] 0),[45]),(aq.get [] 5,am 120 (aj aC aB 0 5),al (ap.get [] 0),[63]),(aq.get [] 6,am 480 (aj aC aB 0 6),al (ap.get [] 0),[196]),(aq.get [] 1,am 15 (aj aC aB 1 1),al (ap.get [] 1),aN [",CKv2~,CKv_~,LMe]A*~,CKvd~M+9C/~<4l7/p~$w$I,n~04a%aq~0UGn.<~",".fgpx2~/,N^DX~FE;KG`~/,N^D^~Go4[1C~0UGn.A~"]),(aq.get [] 2,am 2 (aj aC aB 1 2),al (ap.get [] 1),dN "0~VF6~5To~<g~9u~BJ~?X~:)X~5}_~:#u~6(B~k:~hH~py~n,~"),(aq.get [] 3,am 60 (aj aC aB 1 3),al (ap.get [] 1),aN ["<ba~<bu~5cuG@~SMG8~%Js6~VB>w~(?ju~=2r,~=tXR~:=zH~;$ao~kN_g~","<L/e~nCVJ~?A'H~"]),(aq.get [] 4,am 64 (aj aC aB 1 4),al (ap.get [] 1),aN ["06~GT*N~04N>~5BZ~3@V~9Fc~7D_~3Ge_~0Pkw~3CaV~0Tp$~Ud@~Sb<~","YhH~WfD~"]),(aq.get [] 5,am 120 (aj aC aB 1 5),al (ap.get [] 1),aN [",CKv@~5d*r<~,Au~GcL4|NlX~$%Nfa'ra~GABy=&Pg~$FW}DP2R~kq9w/a~","lWdQ$R~%hC,vL~%%tR&Z~FY/2,]{s~_D64,]_~$FVdW#8B~GAA`OSVV~"]),(aq.get [] 6,am 480 (aj aC aB 1 6),al (ap.get [] 1),aN ["$4To7]~$FW[]cf,~HL&Zk~.E~/l~4)~5O~$K]K7,Z~GI'hj8~$J3O2ET~","E{1L}w~_f~^?~eI~d#~"]),(aq.get [] 2,am 1 (aj aC aB 2 2),al (ap.get [] 2),[7]),(aq.get [] 3,am 60 (aj aC aB 2 3),al (ap.get [] 2),[9]),(aq.get [] 4,am 64 (aj aC aB 2 4),al (ap.get [] 2),[11]),(aq.get [] 5,am 120 (aj aC aB 2 5),al (ap.get [] 2),[15]),(aq.get [] 6,am 480 (aj aC aB 2 6),al (ap.get [] 2),[146]),(aq.get [] 3,am 30 (aj aC aB 3 3),al (ap.get [] 3),aN ["<b]~8~:~G}a~H$,~H%R~SNFc~=bH~%Kra~$$Ho~VC>F~TvpT~(@jD~&t@R~","VL~Ws~Y>~Ze~Pi~R4~SZ~U&~kO_6~j(5D~<M/4~;%aB~nDUu~lx-(~?B&s~","=uX&~"]),(aq.get [] 4,am 64 (aj aC aB 3 4),al (ap.get [] 3),aN ["<~R`NX~VFB~>3>H~5T{~UTK{~<s~g'k~:&~$<P~BV~k1V~?e~(F<~:)e~","=q|k~5}k~jb9Z~:$&~:}$H~6(N~mV6}~kF~$,w$~hT~E0e~q*~$1%k~n8~","I:P~"]),(aq.get [] 5,am 120 (aj aC aB 3 5),al (ap.get [] 3),aN ["<bc~,C;OX~<};*e~,L_ClDw~,LMgkV_~,M56vh*~0)[6~$+q30L~.]/R~","$+ofeL~2yXX~$+t(-o~1Q,u~$+rZbo~06|fuu~VZF;N_m~0wEj;_~","V[+`R%V~.i%b3o~VXx?J).~/MONC{~VY]j79:~G+F8~$,-4vN~E^uT~","$,+hON~I{CZ~$,0)sq~HRrw~$,.]Lq~"]),(aq.get [] 6,am 480 (aj aC aB 3 6),al (ap.get [] 3),aN ["$#I1~nmqDL~%`QWm$~_DK{Pxy~$wTYrP~k{?Vye(~$2.`>~EH^?c~$0b3Z~","EG5tc~$5#]a~EKR=*~$3V0}~EJ*r*~$u&*Z=F~wHX]YT~$zqGH%u~","$.5g@?*~h,SJ[vc~uz]X#q~$yGQ-.6~+,V9@}~$I0J@~E``*e~$Gcy]~","E_7_e~$L%Gc~EcT(,~$JWw$~Eb,],~"]),(aq.get [] 4,am 32 (aj aC aB 4 4),al (ap.get [] 4),aN ["/w~R~Du#wX~T~6@XI6~VFZ~Fy2(i~5U8~RaAF~=0~v(u~:>~UY=2~Bo~","&o$a~?}~6,L)F~:)}~U;;$$~6#(~4(=x6~:$>~W?I04~6(g~k'zZ~k_~",";<b.~hm~m{vF~qB~>5]u~nP~"]),(aq.get [] 5,am 120 (aj aC aB 4 5),al (ap.get [] 4),aN ["%2AN~&1o~3&~$2]~%6K:~*;Z~%8P0~(<H~VZ.6O1c~$JbY6[{~w0%ZZ4~","U(MOa{}~V+V]t1B~$z92mhc~GXL$Yo~0?`6UF~$.&q40~&rRuP~$/(v;&~","%pMt>~lCpN~=A?&~$nHwD~$+}g32~;U[;8~F*AX~<WcD2~GSp@~=YjM,~","I#C(~>[qV&~JLqk~"]),(aq.get [] 6,am 480 (aj aC aB 4 6),al (ap.get [] 4),aN ["gue~$MZe~%5.~$2a~l$P~$QeP~TbM&~%V^CJ~+4Ca<~$FC~%K^~01dV~","-8Qs4~GyaQ6N~&f-66~0>weC.~$-iy~$oNy~j0W>~3tggP~$1se~$sXe~","m)Xi~5xuyD~0Cs5&L~$?@Zu.~%gal4:~6oYc4~.x#3N]~$=<Ln]~%e]f5y~","4nH[V~"]),(aq.get [] 5,am 60 (aj aC aB 5 5),al (ap.get [] 5),aN [",MEmpv.~,M%+(Mi~$('8Z8H~$(G{G`o~$y+H,@~%>n5Sg~5dlX_~5ce'<~","GHoeq~+H3J~%`c{m~$YAV8~S99h$GV(~S(c.`3H]~$2+N5+E{~|Sppr8T~","4ud+qRe~4C|/Oo0~$qT.q/*~>1yM(,~=)gduM~9pClO~%kzvrJ~ZW18u~","(huLHNE~SIjUc=cI~k{Gp?*(~$B[<s|R@~k~'.}~)N~*u~%*,~$':C>~","$MUF~$MVm~&]~$NWo~%+R~%,y~((~%5?:~&,T~&-{~$NY:~%5B,~%.E~&0n~","%5@a~$NZa~&/G~%/l~'0I~$':F1~,@~$MY_~$':Df~'1p~$MX8~-g~"]),(aq.get [] 6,am 480 (aj aC aB 5 6),al (ap.get [] 5),aN ["$%7QT{_D~$wTYlm~$Kb-:8y~$JWDBuo~$J815WV~$I.N((o~XI>@~>-m<C2~","I/2Aw~I0Yki~I,=J8~I-et*~4)~6v~5O~8A~$MgW62~S$>.9X~E/fFp=}~","%AI{*~&rQ')~$Ni[i/~Qz2uQa~E/gHtpy~_f~d#~eI~^?~[t~g+et4~bW~","S%.rj}~_f~[RJV~eI~$LT_02~^?~ED_0B~d#~$&NQm8B~a1~$0;_2~fp~","g[rR{~S'00)0~fp~i,v*3~a1~h,ATN~d#~S&/NK=~^?~$&PS*QQ~eI~","GEoA@~_f~FE:l^~bW~$&ORHt]~[t~"])]
def dA:=fU ["~2(-uHL`l~$-:I,TLZ~;Ty=[S#~2]I;8RY#~&i2y.u85~7e|%bKM#~","$8UK#pl$~*,%4L|G#~fa9XIBY$~(0)K`_)#~bAqpO}Y#~$h936/d;#~","$@7Zc/PY#~$[n82[G$~$R:U[JM$~r{::8e5#~$,.s9CIG$~O@*iBFA#~","$%EXN%jx$~@ox/Wo5$~$yQ9m45$~m7%jCcn$~%soQ?ahG~N>Wdj=G#~","+Ol(Ddx$~<OG3.1l$~<OG3.1l$~&aepx7Y#~3l.yTCG#~~tedtBQl#~","$2dB+>M##~$4][R/%G$~IG>?Fa5#~650_4oY#~~"]
lemma l7:aJ 37 (aZ bD 3 37 aY cV) dA=true:=by d1
lemma l8:(cV.toList.all fun it=>a5 (4 ^ 3) it.1 && it.2.2.1.all fun p=>a5 (4 ^ 3) p.1)=true:=by d1
def co:=bv [(aq.get [] 6,am 240 (aj aC aB 6 6),al (aH 3 0 8),[]),(aq.get [] 6,am 240 (aj aC aB 6 6),al (aH 3 8 8),aN ["_|&:~;<,W:mAa~$O)8PT~.E~SE@Q~4)~DF1UT7-~E/lTGyN~m7Ajg~","R#9N`u~RaK7oL~[t~Qz#lsd~bW~E/h;m5Q~$1V,J~;=^r9n*{~S&]-ng~","$'In?~/l~%[V;HO~5O~E1|I0&V~$uHe*X~T3.6h}~$.sBNH~&bbc+~^?~","$OZnGb~d#~DtV/RF0~g&:{1K8~$[$i~17~;<(m3#fD~6v~;,=Eg'8a~","$';=NNo~&baxo~$2-GK(~E/g8Ck{~_f~Qx{;E}~eI~k?JCBL~EK5-QkJ~2^~","wC_~8A~$'}7nWH~T3Kv(@~SJ`Jk&~i1}Ra~E18uZ98~a1~$NWDuZ~fp~","%_1,o~$>/^WY$~4)~V><=~.E~$PmgJp~%.dMO~$&Rs@2'~UcsX0:i~Ic9.:~","E/f4q8k~fp~Qwwhnn~a1~<.a@@B~$*Bj+~5O~E/hy}*h~/l~gY%+2~","$(cgARc~%;/)/;~%YV:Nx~eI~$MSrJ|~_f~$Z^^4~FAN%*~6v~;<()bCmN~","17~E0O}pp9~R_s:Il~RbbwV_~;,=gLF:P~d#~%.#Nt~^?~)pBc~8A~","$neX<$~2^~$'9g3_R~$r,'(.~$-?E,X~$'{6D<S~kD%sFA~S$){zq~bW~","f&f{t~[t~"]),(aq.get [] 6,am 240 (aj aC aB 6 6),al (aH 3 16 8),[])]
def dD:=fU ["~~~~~~~~~~~~~~~~~~~%/$QV|G$~~~~~~~~~~~$)#h<}5#~~~~$)#h<}5$~","(A&kJz##~~"]
lemma mf:aJ 37 (aZ bD 3 37 aY co) dD=true:=by d1
lemma mg:(co.toList.all fun it=>a5 (4 ^ 3) it.1 && it.2.2.1.all fun p=>a5 (4 ^ 3) p.1)=true:=by d1
def cn:=bv [(aq.get [] 6,am 240 (aj aC aB 6 6),al (aH 3 24 8),aN [",CKvS~%9~$qNR~G|~G|~G|~G|~$X'~$]>~$RC~$VZ~%GN~$ay{*~Gyx/$R~","$o85~j0<<~$s<=~m)8(~$=h:R*~$>j?V.~$;d0I}~$<f5N&~wPPf.o~_t{>~","$-U'~3tgQ2~$1Y/~5xu^B~W?efT~V=`bP~U;Z^L~T9UYH~.l`]8v<~Q3U~","FU~FU~FU~FU~Com6~Cohz~CogR~Coc;~,LnHx;S~M`~M`~M`~M`~fOEh]lU~","$RHZu[~$(d92ny~$&SsM9L~+?zH_~4:m[(KIFt~$rJD)N[~;<,IJm{6~","4:n/Z%%Lw~EL0Vi`4~DxY#2Y1~W)Qw;=~R<WBZLhu~EL/Nvha~W(J)Ci~","R<WARYqG~DxWv?b^~DxZ%7^4~EL1Xnd9~W*S|?A~R<WC]Qly~L9~L9~L9~","L9~fOFjbpX~$QFUqV~$(e;7s#~$&RqH5I~"]),(aq.get [] 6,am 240 (aj aC aB 6 6),al (aH 3 32 8),[]),(aq.get [] 6,am 240 (aj aC aB 6 6),al (aH 3 40 8),aN ["+T$6vR*~k>zZ2j~?ke1f%~vO~m5v)f~R#'_^8~zh~FMbMVZ~&4(qL~",";<Z}*Xfy~%[qs?-~u)~|3~<u^[=%~g&p`5y?~DtVa-TQ~;<(+R(<2~u)~|3~","E0Rj=x9~DI'FJrH~$-CF1R~vO~SK{tL&~DEIsN_g~zh~,W/K,^y~E/l?h(7~","u)~|3~S+9'{S~Gyb]@*~vO~fOH&Uwk~$(f$&G-~zh~vO~ReQ=ZJ~DDcHup4~","zh~;<(m|]+f~u)~|3~E1:8tio~"]),(aq.get [] 6,am 240 (aj aC aB 6 6),al (aH 3 48 8),[])]
def dC:=fU ["~~~~~~~~~~~~~;#4)Ol#~~~~~~%/$QV|G$~&5%;q{Y#~~~~~;#4)Ol#~",";#4)Ol#~;#4)Ol#~~~$)#h<}5#~~~~$)#h<}5$~$)#h<}5#~&5%;q{Y$~"]
lemma md:aJ 37 (aZ bD 3 37 aY cn) dC=true:=by d1
lemma me:(cn.toList.all fun it=>a5 (4 ^ 3) it.1 && it.2.2.1.all fun p=>a5 (4 ^ 3) p.1)=true:=by d1
def cm:=bv [(aq.get [] 6,am 240 (aj aC aB 6 6),al (aH 3 56 8),aN ["0v,.(f~E{b.?b5~$Lk?1E~03]S3q~W(Or78~$&Pm>-A~%G6{g~:g#53g[n~","$OqN=P~DI&GQO(~/L2y?'~.edCJ2~"])]
def dB:=dS "~~~~~~~~~~~~~~~~~~~~~~~~~~S#E/}Y#~S#E/}Y#~~~~~~~%/$QV|G#~~~"
lemma l9:aJ 37 (aZ bD 3 37 aY cm) dB=true:=by d1
lemma mc:(cm.toList.all fun it=>a5 (4 ^ 3) it.1 && it.2.2.1.all fun p=>a5 (4 ^ 3) p.1)=true:=by d1
def lQ:=dS ")#BNt`##~<6M9Cl#$~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~"
lemma ou:bh [fc,fb,fa,e9,dE,dI,dH,dG,dF,dA,dD,dC,dB] lQ 0 37=true:=by d1
lemma og:fV 37 15 9572135731200 3 lQ=true:=by d1
lemma nA:([dX.toList,dW.toList,dV.toList].flatten).map (fun it=>(it.1,it.2.1,it.2.2.1)) =
 (List.range 47).map (fun k=>(aF.get [] k,af (match (fH)[k]? with | some s=>s | none=>(false,0)),aX)):=by rfl
lemma nz:([dU.toList].flatten).map (fun it=>(it.1,it.2.1,it.2.2.1)) =
 (List.range 47).map (fun k=>(aF.get [] k,af (match (fG)[k]? with | some s=>s | none=>(false,0)),ao)):=by rfl
lemma lT:(([cW.toList].flatten).map (fun it=>(it.1,it.2.1,it.2.2.1))) ++ [(aR.get [] 2,am 315 (aj a7 a4 2 2),al (bb.get [] 2))] =
 (dk 3 a7 a4 bb aR cT).map (fun it=>(it.1,it.2.1,it.2.2.1)):=by rfl
lemma lU:([cu.toList,ct.toList,cr.toList,cq.toList].flatten).map (fun it=>(it.1,it.2.1,it.2.2.1)) =
 [(aR.get [] 2,am 315 (aj a7 a4 2 2),al (a9 3 0 8)),(aR.get [] 2,am 315 (aj a7 a4 2 2),al (a9 3 8 8)),(aR.get [] 2,am 315 (aj a7 a4 2 2),al (a9 3 16 8)),(aR.get [] 2,am 315 (aj a7 a4 2 2),al (a9 3 24 8)),(aR.get [] 2,am 315 (aj a7 a4 2 2),al (a9 3 32 8)),(aR.get [] 2,am 315 (aj a7 a4 2 2),al (a9 3 40 8)),(aR.get [] 2,am 315 (aj a7 a4 2 2),al (a9 3 48 8)),(aR.get [] 2,am 315 (aj a7 a4 2 2),al (a9 3 56 8))]:=by rfl
lemma lR:(([cV.toList].flatten).map (fun it=>(it.1,it.2.1,it.2.2.1))) ++ [(aq.get [] 6,am 240 (aj aC aB 6 6),al (ap.get [] 6))] =
 (dk 7 aC aB ap aq b5).map (fun it=>(it.1,it.2.1,it.2.2.1)):=by rfl
lemma lS:([co.toList,cn.toList,cm.toList].flatten).map (fun it=>(it.1,it.2.1,it.2.2.1)) =
 [(aq.get [] 6,am 240 (aj aC aB 6 6),al (aH 3 0 8)),(aq.get [] 6,am 240 (aj aC aB 6 6),al (aH 3 8 8)),(aq.get [] 6,am 240 (aj aC aB 6 6),al (aH 3 16 8)),(aq.get [] 6,am 240 (aj aC aB 6 6),al (aH 3 24 8)),(aq.get [] 6,am 240 (aj aC aB 6 6),al (aH 3 32 8)),(aq.get [] 6,am 240 (aj aC aB 6 6),al (aH 3 40 8)),(aq.get [] 6,am 240 (aj aC aB 6 6),al (aH 3 48 8)),(aq.get [] 6,am 240 (aj aC aB 6 6),al (aH 3 56 8))]:=by rfl
lemma p4 (y:Fin (4 ^ 3)->ℝ) :
  ((dX.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum+((dW.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum+((dV.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum=(∑ oid:Fin 37,aP fc oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP fb oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP fa oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y):=by
 have h0:=ci (n:=3) (nReps:=37) (by d1) (by d1) bu oA oz y;have h1:=ci (n:=3) (nReps:=37) (by d1) (by d1) bu oy ox y;have h2:=ci (n:=3) (nReps:=37) (by d1) (by d1) bu ow ov y;rw[h0,h1,h2]
lemma p0 (y:Fin (4 ^ 3)->ℝ) :
  ((dU.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum=(∑ oid:Fin 37,aP e9 oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y):=by
 have h0:=ci (n:=3) (nReps:=37) (by d1) (by d1) bu ot os y;rw[h0]
lemma pg (y:Fin (4 ^ 3)->ℝ) :
  ((cW.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum=(∑ oid:Fin 37,aP dE oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y):=by
 have h0:=ci (n:=3) (nReps:=37) (by d1) (by d1) bu mi mh y;rw[h0]
lemma ph (y:Fin (4 ^ 3)->ℝ) :
  ((cu.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum+((ct.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum+((cr.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum+((cq.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum=(∑ oid:Fin 37,aP dI oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dH oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dG oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dF oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y):=by
 have h0:=ci (n:=3) (nReps:=37) (by d1) (by d1) bu ms mr y;have h1:=ci (n:=3) (nReps:=37) (by d1) (by d1) bu mq mo y;have h2:=ci (n:=3) (nReps:=37) (by d1) (by d1) bu mn mm y;have h3:=ci (n:=3) (nReps:=37) (by d1) (by d1) bu ml mj y;rw[h0,h1,h2,h3]
lemma pe (y:Fin (4 ^ 3)->ℝ) :
  ((cV.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum=(∑ oid:Fin 37,aP dA oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y):=by
 have h0:=ci (n:=3) (nReps:=37) (by d1) (by d1) bu l8 l7 y;rw[h0]
lemma pf (y:Fin (4 ^ 3)->ℝ) :
  ((co.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum+((cn.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum+((cm.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum=(∑ oid:Fin 37,aP dD oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dC oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dB oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y):=by
 have h0:=ci (n:=3) (nReps:=37) (by d1) (by d1) bu mg mf y;have h1:=ci (n:=3) (nReps:=37) (by d1) (by d1) bu me md y;have h2:=ci (n:=3) (nReps:=37) (by d1) (by d1) bu mc l9 y;rw[h0,h1,h2]
lemma bI:1 < 4 ^ 3:=by d1
noncomputable def oc (i:Fin 3) (z:Fin (4 ^ 3)->ℝ):ℝ :=
 match i.val with
 | 0=>1
 | 1=>∑ a ∈ Finset.univ.erase (⟨0,by p1⟩:Fin (4 ^ 3)),(z a) ^ 2
 | _=>lK 3 z
noncomputable def pL (i:Fin 7) (z:Fin (4 ^ 3)->ℝ):ℝ :=
 match i.val with
 | 0=>z ⟨1,bI⟩
 | 1=>dP 3 bI z
 | 2=>(z ⟨1,bI⟩) ^ 3
 | 3=>z ⟨1,bI⟩*(((aG 3 z*aG 3 z).trace).re / (2 ^ 3:ℝ))
 | 4=>z ⟨1,bI⟩*(((bo 3 z*bo 3 z).trace).re / (2 ^ 3:ℝ))
 | 5=>gE 3 z
 | _=>f0 3 z
noncomputable def eN (z:Fin (4 ^ 3)->ℝ):ℝ :=
 ∑ i:Fin 3,∑ j:Fin 3,if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj a7 a4 i.val j.val)*(oc i z*oc j z) else 0
noncomputable def eM (z:Fin (4 ^ 3)->ℝ):ℝ :=
 ∑ i:Fin 7,∑ j:Fin 7,if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj aC aB i.val j.val)*(pL i z*pL j z) else 0
noncomputable def iP (z:Fin (4 ^ 3)->ℝ):ℝ :=
 (∑ i:Fin 96,∑ j:Fin 96,if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj cD bR i.val j.val)*(aa 3 (bL.get [] i.val) z*aa 3 (bL.get [] j.val) z) else 0)*bK 2 (7:ℝ) z
noncomputable def iN (z:Fin (4 ^ 3)->ℝ):ℝ :=
 (∑ i:Fin 64,∑ j:Fin 64,if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj fE cU i.val j.val)*(aa 3 (cJ.get [] i.val) z*aa 3 (cJ.get [] j.val) z) else 0)*bK 2 (7:ℝ) z
noncomputable def iO (z:Fin (4 ^ 3)->ℝ):ℝ :=
 (∑ i:Fin 64,∑ j:Fin 64,if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj eU cM i.val j.val)*(aa 3 (cK.get [] i.val) z*aa 3 (cK.get [] j.val) z) else 0)*bK 2 (7:ℝ) z
noncomputable def iM (z:Fin (4 ^ 3)->ℝ):ℝ :=
 (∑ i:Fin 96,∑ j:Fin 96,if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj de cy i.val j.val)*(aa 3 (bL.get [] i.val) z*aa 3 (bL.get [] j.val) z) else 0)*(1 - (z ⟨1,bI⟩) ^ 2)
noncomputable def iK (z:Fin (4 ^ 3)->ℝ):ℝ :=
 (∑ i:Fin 64,∑ j:Fin 64,if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj f2 eT i.val j.val)*(aa 3 (cJ.get [] i.val) z*aa 3 (cJ.get [] j.val) z) else 0)*(1 - (z ⟨1,bI⟩) ^ 2)
noncomputable def iL (z:Fin (4 ^ 3)->ℝ):ℝ :=
 (∑ i:Fin 64,∑ j:Fin 64,if i.val<=j.val then (if i=j then (1:ℝ) else 2)*an (aj gF fD i.val j.val)*(aa 3 (cK.get [] i.val) z*aa 3 (cK.get [] j.val) z) else 0)*(1 - (z ⟨1,bI⟩) ^ 2)
noncomputable def pE (z:Fin (4 ^ 3)->ℝ):ℝ:=eN z+eM z+iP z+iN z+iO z+iM z+iK z+iL z
lemma p9 (y:Fin (4 ^ 3)->ℝ) (hy:bM 3 y):0<=pE y:=by
 have bk:0<=bK 2 (7:ℝ) y:=kG (m:=2) (c_sub:=7) (by n1) no hy;have bm:0<=1 - (y ⟨1,bI⟩) ^ 2:=fR (m:=2) hy;have ab:0<=eN y:=bt a7 a4 lP (fun i=>bF lA i.val (qt _) i.isLt) (fun i=>oc i y);have ak:0<=eM y:=bt aC aB lO (fun i=>bF ly i.val (qt _) i.isLt) (fun i=>pL i y)
 have ax:0<=iP y:=sx (bt cD bR pp (fun i=>bF oJ i.val (qt _) i.isLt) (fun i=>aa 3 (bL.get [] i.val) y)) bk;have az:0<=iN y:=sx (bt fE cU pk (fun i=>bF oD i.val (qt _) i.isLt) (fun i=>aa 3 (cJ.get [] i.val) y)) bk;have a0:0<=iO y:=sx (bt eU cM pn (fun i=>bF oG i.val (qt _) i.isLt) (fun i=>aa 3 (cK.get [] i.val) y)) bk
 have a2:0<=iM y:=sx (bt de cy pd (fun i=>bF oq i.val (qt _) i.isLt) (fun i=>aa 3 (bL.get [] i.val) y)) bm;have bc:0<=iK y:=sx (bt f2 eT o9 (fun i=>bF oj i.val (qt _) i.isLt) (fun i=>aa 3 (cJ.get [] i.val) y)) bm;have bi:0<=iL y:=sx (bt gF fD pb (fun i=>bF on i.val (qt _) i.isLt) (fun i=>aa 3 (cK.get [] i.val) y)) bm
 unfold pE;linarith
lemma pQ (y:Fin (4 ^ 3)->ℝ):ac 3 iP y+ac 3 iN y+ac 3 iO y =
  (∑ bc:Fin 37,aP fc bc.val*ac 3 (aa 3 (aY.get [] bc.val)) y)+(∑ bc:Fin 37,aP fb bc.val*ac 3 (aa 3 (aY.get [] bc.val)) y)+(∑ bc:Fin 37,aP fa bc.val*ac 3 (aa 3 (aY.get [] bc.val)) y):=by
 unfold iP iN iO;rw[po y,pj y,pl y];have ak:(∑ bc:Fin 47,aP io bc.val*ac 3 (fun z=>aa 3 (aF.get [] bc.val) z*bK 2 (7:ℝ) z) y+∑ bc:Fin 47,aP ik bc.val*ac 3 (fun z=>aa 3 (aF.get [] bc.val) z*bK 2 (7:ℝ) z) y+∑ bc:Fin 47,aP il bc.val*ac 3 (fun z=>aa 3 (aF.get [] bc.val) z*bK 2 (7:ℝ) z) y) =
   ∑ bc:Fin 47,aP fH bc.val*ac 3 (fun z=>aa 3 (aF.get [] bc.val) z*bK 2 (7:ℝ) z) y:=by
  s1[← qn];a1 qj rfl;intro bc _;have az:=a3 oL bc.val (qt _) bc.isLt;s1[List.length_cons,List.length_nil,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,List.getElem_cons_zero,List.getElem_cons_succ,sr] at az;rw[← az];ring
 rw[ak];have ab:∀ bc:Fin 47,aP fH bc.val*ac 3 (fun z=>aa 3 (aF.get [] bc.val) z*bK 2 (7:ℝ) z) y =
   an (af (match (fH)[bc.val]? with | some s=>s | none=>(false,0)))*ac 3 (fun z=>aa 3 (aF.get [] bc.val) z*ag 3 aX z) y:=by
  intro bc;have a0:(fun z=>aa 3 (aF.get [] bc.val) z*bK 2 (7:ℝ) z) =
    fun z=>aa 3 (aF.get [] bc.val) z*ag 3 aX z:=by
   funext z;rw[show ag 3 aX z=bK 2 (7:ℝ) z from eZ 2 7 z]
  rw[a0,ck];cases h:(fH)[bc.val]? <;> simp[aP,h,a6]
 simp_rw [ab];rw[← p4 y];have ax:(((dX.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum+((dW.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum+((dV.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum) =
   (([dX.toList,dW.toList,dV.toList].flatten).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum:=by
  s1[q0,q2,q9,rb,List.sum_append];ring
 rw[ax];have a2:=sm (fun l=>(l.map fun p=>an p.2.1*ac 3 (fun z=>aa 3 p.1 z*ag 3 p.2.2 z) y).sum) nA;s1[q4] at a2;rw[show (List.map (fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y) [dX.toList,dW.toList,dV.toList].flatten).sum =
   (List.map (fun k=>an (af (match (fH)[k]? with | some s=>s | none=>(false,0)))*ac 3 (fun z=>aa 3 (aF.get [] k) z*ag 3 aX z) y) (List.range 47)).sum from a2]
 rw[qD (fun k=>an (af (match (fH)[k]? with | some s=>s | none=>(false,0)))*ac 3 (fun z=>aa 3 (aF.get [] k) z*ag 3 aX z) y) 47,← qU _ qX];rw[show (List.range 47).toFinset=Finset.range 47 by ext x;simp]
lemma pP (y:Fin (4 ^ 3)->ℝ):ac 3 iM y+ac 3 iK y+ac 3 iL y =
  (∑ bc:Fin 37,aP e9 bc.val*ac 3 (aa 3 (aY.get [] bc.val)) y):=by
 unfold iM iK iL;rw[pc y,o8 y,pa y];have ak:(∑ bc:Fin 47,aP ij bc.val*ac 3 (fun z=>aa 3 (aF.get [] bc.val) z*(1 - (z ⟨1,bI⟩) ^ 2)) y+∑ bc:Fin 47,aP ig bc.val*ac 3 (fun z=>aa 3 (aF.get [] bc.val) z*(1 - (z ⟨1,bI⟩) ^ 2)) y+∑ bc:Fin 47,aP ii bc.val*ac 3 (fun z=>aa 3 (aF.get [] bc.val) z*(1 - (z ⟨1,bI⟩) ^ 2)) y) =
   ∑ bc:Fin 47,aP fG bc.val*ac 3 (fun z=>aa 3 (aF.get [] bc.val) z*(1 - (z ⟨1,bI⟩) ^ 2)) y:=by
  s1[← qn];a1 qj rfl;intro bc _;have az:=a3 oK bc.val (qt _) bc.isLt;s1[List.length_cons,List.length_nil,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,List.getElem_cons_zero,List.getElem_cons_succ,sr] at az;rw[← az];ring
 rw[ak];have ab:∀ bc:Fin 47,aP fG bc.val*ac 3 (fun z=>aa 3 (aF.get [] bc.val) z*(1 - (z ⟨1,bI⟩) ^ 2)) y =
   an (af (match (fG)[bc.val]? with | some s=>s | none=>(false,0)))*ac 3 (fun z=>aa 3 (aF.get [] bc.val) z*ag 3 ao z) y:=by
  intro bc;have a0:(fun z=>aa 3 (aF.get [] bc.val) z*(1 - (z ⟨1,bI⟩) ^ 2)) =
    fun z=>aa 3 (aF.get [] bc.val) z*ag 3 ao z:=by
   funext z;rw[eY bI z]
  rw[a0,ck];cases h:(fG)[bc.val]? <;> simp[aP,h,a6]
 simp_rw [ab];rw[← p0 y];have ax:(((dU.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum) =
   (([dU.toList].flatten).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum:=by
  s1[q0,q2,q9]
 rw[ax];have a2:=sm (fun l=>(l.map fun p=>an p.2.1*ac 3 (fun z=>aa 3 p.1 z*ag 3 p.2.2 z) y).sum) nz;s1[q4] at a2;rw[show (List.map (fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y) [dU.toList].flatten).sum =
   (List.map (fun k=>an (af (match (fG)[k]? with | some s=>s | none=>(false,0)))*ac 3 (fun z=>aa 3 (aF.get [] k) z*ag 3 ao z) y) (List.range 47)).sum from a2]
 rw[qD (fun k=>an (af (match (fG)[k]? with | some s=>s | none=>(false,0)))*ac 3 (fun z=>aa 3 (aF.get [] k) z*ag 3 ao z) y) 47,← qU _ qX];rw[show (List.range 47).toFinset=Finset.range 47 by ext x;simp]
lemma p8 (y:Fin (4 ^ 3)->ℝ):ac 3 eN y =
   (∑ oid:Fin 37,aP dE oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dI oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dH oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dG oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dF oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y):=by
 have a0:=e0 (n:=3) (r:=3) (stabOnly:=false) bI bu
   (U:=a7) (Y:=a4) (polyLists:=bb) (m0s:=aR) (lens:=cT) (cWits:=dT) (P:=oc)
   (fun i z=>by
     fin_cases i
     . x1 (iD 3 z).symm
     . x1 (iC 3 z).symm
     . x1 (iB 3 z).symm)
   (fun j v _ z=>by
     fin_cases j
     . change (1:ℝ)=1;rfl
     . dsimp only [oc];x1 fX (ba 3 v) z
     . dsimp only [oc];x1 lv v z)
   (fun i=>by fin_cases i;x1 k3;x1 k0;x1 kZ)
   (fun i=>by fin_cases i;x1 k6;x1 k5;x1 k4)
   (fun i=>by fin_cases i;x1 ky;x1 kx;x1 kw) y
 rw[show ac 3 eN y=_ from a0];have a2:=sm (fun l=>(l.map fun p=>an p.2.1*ac 3 (fun z=>aa 3 p.1 z*ag 3 p.2.2 z) y).sum) lT;s1[rb,List.sum_append,q4,qV,r6,rj,List.sum_nil,sr] at a2;have bc:=sm (fun l=>(l.map fun p=>an p.2.1*ac 3 (fun z=>aa 3 p.1 z*ag 3 p.2.2 z) y).sum) lU;s1[q4,qV,r6,rj,List.sum_nil,sr] at bc
 have az:an (am 315 (aj a7 a4 2 2))*ac 3 (fun z=>aa 3 (aR.get [] 2) z*ag 3 (al (bb.get [] 2)) z) y =
     (([cu.toList,ct.toList,cr.toList,cq.toList].flatten).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum:=by
   rw[show (([cu.toList,ct.toList,cr.toList,cq.toList].flatten).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum=_ from bc];rw[show bb.get [] 2=e6 3 from rfl,dt];s1[cO,mul_add,sw]
 have ak:(((cW.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum) =
     (([cW.toList].flatten).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum:=by
   s1[q0,q2,q9]
 have ax:(((cu.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum+((ct.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum+((cr.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum+((cq.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum) =
     (([cu.toList,ct.toList,cr.toList,cq.toList].flatten).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum:=by
   s1[q0,q2,q9,rb,List.sum_append,sw]
 have bi:=pg y;have bk:=ph y;have ab:((dk 3 a7 a4 bb aR cT).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum =
     (([cW.toList].flatten).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum +
     (([cu.toList,ct.toList,cr.toList,cq.toList].flatten).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum:=by
   rw[← az];x1 a2.symm
 rw[ab,← ak,← ax,bi,bk];s1[sw]
lemma p7 (y:Fin (4 ^ 3)->ℝ):ac 3 eM y =
   (∑ oid:Fin 37,aP dA oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dD oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dC oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dB oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y):=by
 have a0:=e0 (n:=3) (r:=7) (stabOnly:=true) bI bu
   (U:=aC) (Y:=aB) (polyLists:=ap) (m0s:=aq) (lens:=b5) (cWits:=cg) (P:=pL)
   (fun i z=>by
     fin_cases i
     . x1 (eX bI z).symm
     . x1 (e8 bI z).symm
     . x1 (eW bI z).symm
     . x1 (eF bI z).symm
     . x1 (eG bI z).symm
     . x1 (gU bI z).symm
     . x1 (eL bI z).symm)
   (fun j v hv z=>by
     have hv':ad 3 1 v.val=false:=hv rfl;have bc:as (ba 3 v) z ⟨1,bI⟩=z ⟨1,bI⟩:=by
       unfold as;rw[cA bI v hv'];simp
     fin_cases j
     . x1 bc
     . x1 e3 bI v hv' z
     . change (as (ba 3 v) z ⟨1,bI⟩) ^ 3=(z ⟨1,bI⟩) ^ 3;rw[bc]
     . change as (ba 3 v) z ⟨1,bI⟩*_ = z ⟨1,bI⟩*_;rw[bc,fA bI v hv' z]
     . change as (ba 3 v) z ⟨1,bI⟩*_ = z ⟨1,bI⟩*_;rw[bc,fz bI v hv' z]
     . x1 i7 bI v hv' z
     . x1 fY bI v hv' z)
   (fun i=>by fin_cases i;x1 kQ;x1 kP;x1 kO;x1 kN;x1 kM;x1 kL;x1 kK)
   (fun i=>by fin_cases i;x1 kX;x1 kW;x1 kV;x1 kU;x1 kT;x1 kS;x1 kR)
   (fun i=>by fin_cases i;x1 kf;x1 ke;x1 kd;x1 kc;x1 kb;x1 ka;x1 j9) y
 rw[show ac 3 eM y=_ from a0];have bi:=sm (fun l=>(l.map fun p=>an p.2.1*ac 3 (fun z=>aa 3 p.1 z*ag 3 p.2.2 z) y).sum) lR;s1[rb,List.sum_append,q4,qV,r6,rj,List.sum_nil,sr] at bi;have bk:=sm (fun l=>(l.map fun p=>an p.2.1*ac 3 (fun z=>aa 3 p.1 z*ag 3 p.2.2 z) y).sum) lS;s1[q4,qV,r6,rj,List.sum_nil,sr] at bk
 have az:an (am 240 (aj aC aB 6 6))*ac 3 (fun z=>aa 3 (aq.get [] 6) z*ag 3 (al (ap.get [] 6)) z) y =
     (([co.toList,cn.toList,cm.toList].flatten).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum:=by
   rw[show (([co.toList,cn.toList,cm.toList].flatten).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum=_ from bk];rw[show ap.get [] 6=cQ 3 from rfl,cX];s1[cO,mul_add,sw]
 have ak:(((cV.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum) =
     (([cV.toList].flatten).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum:=by
   s1[q0,q2,q9]
 have ax:(((co.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum+((cn.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum+((cm.toList).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum) =
     (([co.toList,cn.toList,cm.toList].flatten).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum:=by
   s1[q0,q2,q9,rb,List.sum_append,sw]
 have bm:=pe y;have br:=pf y;have ab:((dk 7 aC aB ap aq b5).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum =
     (([cV.toList].flatten).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum +
     (([co.toList,cn.toList,cm.toList].flatten).map fun it=>an it.2.1*ac 3 (fun z=>aa 3 it.1 z*ag 3 it.2.2.1 z) y).sum:=by
   rw[← az];x1 bi.symm
 rw[ab,← ak,← ax,bm,br];s1[sw]
theorem dual_bound_n3:∀ y:Fin (4 ^ 3)->ℝ,bM 3 y->∑ a:Fin (4 ^ 3),(y a) ^ 2<=(15:ℝ):=by
 have ax:∀ y,ac 3 pE y=((15*9572135731200:Nat):ℝ) - (((4 ^ 3 - 1)*9572135731200:Nat):ℝ)*ac 3 (fun z=>(z ⟨1,bI⟩) ^ 2) y:=by
  intro y;have ab:ac 3 pE y=ac 3 eN y+ac 3 eM y+ac 3 iP y+ac 3 iN y+ac 3 iO y+ac 3 iM y+ac 3 iK y+ac 3 iL y:=by
   unfold pE;s1[fO]
  have ak:ac 3 pE y=(∑ oid:Fin 37,aP fc oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP fb oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP fa oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP e9 oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dE oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dI oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dH oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dG oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dF oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dA oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dD oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dC oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y)+(∑ oid:Fin 37,aP dB oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y):=by
   linarith [ab,pQ y,pP y,p8 y,p7 y]
  have az:ac 3 pE y=∑ oid:Fin 37,aP lQ oid.val*ac 3 (aa 3 (aY.get [] oid.val)) y:=by
   rw[ak];s1[← qn];a1 qj rfl;intro oid _;have a0:=a3 ou oid.val (qt _) oid.isLt;s1[List.length_cons,List.length_nil,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,List.getElem_cons_zero,List.getElem_cons_succ,sr] at a0;rw[← a0];ring
  rw[az];x1 gc bI (by d1) (by d1) (by d1) og y
 x1 dq (n:=3) (target_c:=15) (lcm:=9572135731200) bI (by d1) p9 ax

theorem main (ρ : Matrix (Fin 8) (Fin 8) ℂ) (hρ : IsDensityMatrix ρ)
    (hpurity : ((ρ ^ 2).trace).re ≤ (2 : ℝ) / 15) : ρ ∈ stabPolytope :=
  dual_bound_implies_main dual_bound_n3 ρ hρ hpurity

end OMA.Physics.three_qubit_magic_purity_threshold
