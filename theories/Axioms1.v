(* There exist sets, functions, composition, identity such that they form a monoid. *)

Axiom set : Type.

Axiom Fun : forall (X Y : set), Type.

Notation "X '-->' Y" := (Fun X Y) (at level 80).

Definition dom {X Y : set} (f : X --> Y) : set := X.

Definition cod {X Y : set} (f : X --> Y) : set := Y.

Axiom comp : forall {X Y Z : set} (g : Y --> Z) (f : X --> Y), X --> Z.

Notation "g 'o' f" := (comp g f) (at level 60).

Theorem ocong {X Y Z : set} {f h : X --> Y} {g i : Y --> Z} (h1 : f = h) (h2 : g = i) :
  g o f = i o h.
Proof.
  rewrite h1, h2. reflexivity.
Qed.

Theorem ocongl {X Y Z : set} {f h : X --> Y} {g : Y --> Z} (h1 : f = h) :
  g o f = g o h.
Proof.
  exact (ocong h1 (eq_refl)).
Qed.

Theorem ocongr {X Y Z : set} {f : X --> Y} {g i : Y --> Z} (h2 : g = i) :
  g o f = i o f.
Proof.
  exact (ocong (eq_refl) h2).
Qed.

Axiom id : forall (X : set), X --> X.

Axiom oassoc : forall {X Y Z W : set} (h : Z --> W) (g : Y --> Z) (f : X --> Y),
  (h o g) o f = h o (g o f).

Axiom idright : forall {X Y : set} (f : X --> Y), f o id X = f.

Axiom idleft : forall {X Y : set} (f : X --> Y), id Y o f = f.

Definition isInv {X Y : set} (g : Y --> X) (f : X --> Y) : Prop :=
  (g o f = id X) * (f o g = id Y).

Notation "g '==' f '^-1'" := (isInv g f) (at level 20).

Theorem invUniq {X Y : set} (f : X --> Y) (g g' : Y --> X)
                            (gf : g == f ^-1) (g'f : g' == f ^-1) : g = g'.
Proof.
  destruct gf as [gfid fgid].
  destruct g'f as [g'fid fg'id].
  rewrite <- (idright g), <- fg'id, <- oassoc, gfid.
  exact (idleft g').
Qed.

Theorem invUniqIfExists {X Y : set} (f : X --> Y) :
  (exists (g : Y --> X), g == f ^-1) -> (exists ! (g : Y --> X), g == f ^-1).
Proof.
  intros [g gf].
  exists g.
  split.
  - exact gf.
  - intros g' g'f. exact (invUniq f g g' gf g'f).
Qed.

Structure inv {X Y : set} (f : X --> Y) := MkInv {
  inverse : Y --> X;
  isInverse : inverse == f ^-1;
}.

Arguments MkInv {X Y} f inverse isInverse.

Definition idinv {X : set} : inv (id X) := {|
  inverse := id X;
  isInverse := pair (idleft (id X)) (idleft (id X));
|}.

Definition oinv {X Y Z : set} (f : X --> Y) (g : Y --> Z)
  (finv : inv f) (ginv : inv g) : inv (g o f).
Proof.
  destruct finv as [finv [finvf ffinv]].
  destruct ginv as [ginv [ginvg gginv]].
  apply MkInv with (inverse := finv o ginv).
  split; rewrite oassoc.
  - rewrite <- oassoc with (h := ginv), ginvg, idleft. exact finvf.
  - rewrite <- oassoc with (h := f), ffinv, idleft. exact gginv.
Defined.

Definition invinv {X Y : set} (f : X --> Y) (finv : inv f) : inv (inverse f finv).
Proof.
  destruct finv as [finv [finvf ffinv]].
  simpl.
  apply MkInv with (inverse := f).
  split; assumption.
Defined.

Definition iso (X Y : set) := {f : X --> Y & {g : Y --> X & g == f ^-1}}.

Notation "X '~=' Y" := (iso X Y) (at level 30).

Theorem isoRefl {X : set} : X ~= X.
Proof.
  exists (id X). exists (id X).
  split; exact (idleft (id X)).
Qed.

Theorem isoSymm {X Y : set} : X ~= Y -> Y ~= X.
Proof.
  intros [f [finv [finvf ffinv]]].
  exists finv. exists f.
  split; assumption.
Qed.

Theorem isoTrans {X Z : set} (Y : set)  : X ~= Y -> Y ~= Z -> X ~= Z.
Proof.
  intros [f [finv [finvf ffinv]]] [g [ginv [ginvg gginv]]].
  exists (g o f). exists (finv o ginv).
  split; rewrite oassoc.
  - rewrite <- oassoc with (h := ginv), ginvg, idleft. exact finvf.
  - rewrite <- oassoc with (h := f), ffinv, idleft. exact gginv.
Qed.

(* Uniqueness *)

Definition uniqueness12 {A : Type} : {x : A & forall y : A, x = y} -> A * (forall y z : A, y = z).
Proof.
  intros [x uniq].
  split.
  - exact x.
  - intros y z.
    exact (eq_trans (eq_sym (uniq y)) (uniq z)).
Defined.

Definition uniqueness21 {A : Type} :  A * (forall y z : A, y = z) -> {x : A & forall y : A, x = y}.
Proof.
  intros [x uniq].
  exists x.
  intros y.
  exact (uniq x y).
Defined.

(* There exists a terminal set. *)

Definition isTerminal (T : set) :=
  forall X : set, {t : X --> T & forall (t' : X --> T), t = t'}.

Axiom Terminal : set.

Axiom TerminalUP : isTerminal Terminal.

Notation "1" := Terminal.

Definition terminal (X : set) : X --> 1 :=
  match TerminalUP X with
  | existT _ t _ => t
  end.

Definition terminalUP (X : set) : forall (t' : X --> 1), terminal X = t' :=
  match TerminalUP X  with
  | existT _ t up => fun t' => eq_trans (eq_sym (up (terminal X))) (up t')
  end.

Theorem TerminalIso {T : set} (T1 : 1 ~= T) : isTerminal T.
Proof.
  intros X.
  destruct T1 as [t [bang [bangt tbang]]].
  exists (t o terminal X).
  intros t'.
  rewrite (terminalUP X (bang o t')), <- oassoc, tbang. apply idleft.
Qed.

Theorem TerminalUTI {T : set} (Tt : isTerminal T) : 1 ~= T.
Proof.
  destruct (Tt 1) as [t uniq].
  exists t. exists (terminal T).
  split.
  - rewrite <- (terminalUP 1 (terminal T o t)).
    exact (terminalUP 1 (id 1)).
  - set (oi := uniqueness12 (Tt T)).
    destruct oi as [t' uniq'].
    exact (uniq' (t o terminal T) (id T)).
Qed.

(* Functions are determined on their effects on the elements. *)

Definition In (X : set) := 1 --> X.

Definition apply {X Y : set} (f : X --> Y) (x : In X) : In Y := f o x.

Notation "f '$' x" := (apply f x) (at level 65, right associativity).

Theorem idapply {X : set} {x : In X} : id X $ x = x.
Proof. apply idleft. Qed.

Theorem oapply {X Y Z : set} {g : Y --> Z} {f : X --> Y} {x : In X} :
  g o f $ x = g $ f $ x.
Proof. apply oassoc. Qed.

Axiom Ext : forall {X Y : set} {f g : X --> Y},
  (forall x : In X, f $ x = g $ x) -> f = g.

Definition isSingleton (X : set) := {x : In X & forall y : In X, x = y}.

Definition IffT (A B : Type) : Type := (A -> B) * (B -> A).

Notation "A '<-->' B" := (IffT A B) (at level 70).

Theorem isTerminalIffSingleton (T : set) : isTerminal T <--> isSingleton T.
Proof.
  split; intros h.
  - destruct (h 1) as [t uniq].
    exists t. exact uniq.
  - destruct h as [t uniq].
    apply TerminalIso.
    exists t. exists (terminal T).
    set (oi := uniqueness12 (TerminalUP 1)).
    destruct oi as [_ uniq2].
    specialize (uniq2 (terminal T o t) (id 1)).
    split.
    + assumption.
    + apply Ext. intros t'.
      rewrite <- (uniq t'). unfold apply.
      rewrite oassoc, uniq2, idleft, idright.
      reflexivity.
Qed.

Theorem terminalSingleton : isSingleton 1.
Proof.
  exists (id 1). intros star. transitivity (terminal 1); try apply terminalUP.
  symmetry. apply terminalUP.
Qed.

Theorem terminalStructure (t : In 1) : t = id 1.
Proof.
   exact (eq_trans (eq_sym (terminalUP 1 t)) (terminalUP 1 (id 1))).
Qed.

(* There exists an empty set. *)

Definition isEmpty (X : set) := In X -> False.

Axiom Empty : set.

Axiom EmptyP : isEmpty Empty.

Notation "0" := Empty.

(* For every two sets there exists a product. *)

Definition uniqueT {A : Type} (P : A -> Type) : Type :=
  {x : A & P x & forall x' : A, P x' -> x = x'}.

Definition preproduct (X Y P : set) : Type := (P --> X) * (P --> Y).

Definition isProduct {X Y P : set} (p : preproduct X Y P) :=
  forall (A : set) (f : A --> X) (g : A --> Y),
    uniqueT (fun u : A --> P => ((fst p o u = f) * (snd p o u = g))%type).

Axiom Product : set -> set -> set.

Notation "X '**' Y" := (Product X Y) (at level 25).

Axiom ProductPreProduct : forall (X Y : set), preproduct X Y (Product X Y).

Definition proj1 {X Y : set} : X ** Y --> X := fst (ProductPreProduct X Y).

Definition proj2 {X Y : set} : X ** Y --> Y := snd (ProductPreProduct X Y).

Axiom ProductUP : forall (X Y : set), isProduct (ProductPreProduct X Y).

Definition productUP {X Y : set} : forall (A : set) (f : A --> X) (g : A --> Y),
    uniqueT (fun u : A --> X ** Y => ((proj1 o u = f) * (proj2 o u = g))%type) :=
    ProductUP X Y.

Definition preproductIso {X Y P P' : set}
  (p : preproduct X Y P) (p' : preproduct X Y P') :=
  {j : P --> P' & {jinv : inv j & (fst p' o j = fst p) *
                                  (snd p' o j = snd p) *
                                  (fst p o (inverse j jinv) = fst p') *
                                  (snd p o (inverse j jinv) = snd p')}}.

Theorem ProductIso {X Y P P' : set}
  {p : preproduct X Y P} {p' : preproduct X Y P'} {iso : preproductIso p p'} :
  isProduct p <--> isProduct p'.
Proof.
  destruct p as [px py].
  destruct p' as [p'x p'y].
  destruct iso as [j [[jinv [jinvj jjinv]] [[[h1 h2] h3] h4]]].
  unfold isProduct in *.
  simpl in *.
  split; intros H A f g; destruct (H A f g) as [u [u1 u2] uniq].
  - exists (j o u). split.
    + rewrite <- oassoc, h1. exact u1.
    + rewrite <- oassoc, h2. exact u2.
    + intros u' [u'1 u'2].
      specialize (uniq (jinv o u')).
      assert (i1 : px o (jinv o u') = f).
        rewrite <- oassoc, h3. exact u'1.
      assert (i2 : py o (jinv o u') = g).
        rewrite <- oassoc, h4. exact u'2.
      specialize (uniq (i1, i2)).
      rewrite uniq, <- oassoc, jjinv. apply idleft.
  - exists (jinv o u). split.
    + rewrite <- oassoc, h3. exact u1.
    + rewrite <- oassoc, h4. exact u2.
    + intros u' [u'1 u'2].
      specialize (uniq (j o u')).
      assert (i1 : p'x o (j o u') = f).
        rewrite <- oassoc, h1. exact u'1.
      assert (i2 : p'y o (j o u') = g).
        rewrite <- oassoc, h2. exact u'2.
      specialize (uniq (i1, i2)).
      rewrite uniq, <- oassoc, jinvj. apply idleft.
Qed.

Theorem ProductUTI {X Y P P' : set}
  {p : preproduct X Y P} {p' : preproduct X Y P'}
  (pprod : isProduct p) (p'prod : isProduct p') : preproductIso p p'.
Proof.
  destruct p as [px py].
  destruct p' as [p'x p'y].
  unfold isProduct in *.
  unfold preproductIso.
  destruct (p'prod P px py) as [pp' [pp'1 pp'2] pp'uniq].
  destruct (pprod P' p'x p'y) as [p'p [p'p1 p'p2] p'puniq].
  simpl in *.
  exists pp'.
  refine (let pp'inv := MkInv pp' p'p _ in _).
    exists pp'inv. split; try split; try split; assumption.
  Unshelve.
  destruct (pprod P px py) as [pp [pp1 pp2] ppuniq].
  destruct (p'prod P' p'x p'y) as [p'p' [p'p'1 p'p'2] p'p'uniq].
  split.
  - assert (ppid : pp = id P). exact (ppuniq (id P) ((idright px), (idright py))).
    assert (ppoi : pp = p'p o pp').
      specialize (ppuniq (p'p o pp')).
      assert (oi1 : px o (p'p o pp') = px). rewrite <- oassoc, p'p1. exact pp'1.
      assert (oi2 : py o (p'p o pp') = py). rewrite <- oassoc, p'p2. exact pp'2.
      exact (ppuniq (oi1, oi2)).
    exact (eq_trans (eq_sym ppoi) ppid).
  - assert (p'p'id : p'p' = id P'). exact (p'p'uniq (id P') ((idright p'x), (idright p'y))).
    assert (p'p'oi : p'p' = pp' o p'p).
      specialize (p'p'uniq (pp' o p'p)).
      assert (oi1 : p'x o (pp' o p'p) = p'x). rewrite <- oassoc, pp'1. exact p'p1.
      assert (oi2 : p'y o (pp' o p'p) = p'y). rewrite <- oassoc, pp'2. exact p'p2.
      exact (p'p'uniq (oi1, oi2)).
    exact (eq_trans (eq_sym p'p'oi) p'p'id).
Qed.

Theorem ProductUTI' {X Y P P' : set}
  {p : preproduct X Y P} {p' : preproduct X Y P'}
  (pprod : isProduct p) (p'prod : isProduct p') : P ~= P'.
Proof.
  destruct (ProductUTI pprod p'prod) as [pp' [[p'p [h1 h2]] _]].
  exists pp'. exists p'p. split; assumption.
Qed.

Theorem ProductUTI'' {X Y P : set}
  (p : preproduct X Y P) (pprod : isProduct p) : X ** Y ~= P.
Proof.
  exact (ProductUTI' productUP pprod).
Qed.

Definition liftProduct {X Y A : set} (f : A --> X) (g : A --> Y) :
  uniqueT (fun u : A --> X ** Y => ((proj1 o u = f) * (proj2 o u = g))%type) :=
  productUP A f g.

Notation "'<(' f ',' g ')>'" := (projT1 (sigT_of_sigT2 (liftProduct f g))).

Definition liftProductProj1 {X Y A : set} (f : A --> X) (g : A --> Y) :
  proj1 o <(f, g)> = f := fst (projT2 (sigT_of_sigT2 (liftProduct f g))).

Definition liftProductProj2 {X Y A : set} (f : A --> X) (g : A --> Y) :
  proj2 o <(f, g)> = g := snd (projT2 (sigT_of_sigT2 (liftProduct f g))).

Definition liftProductUnique {X Y A : set} (f : A --> X) (g : A --> Y) :
  forall (h : A --> X ** Y), ((proj1 o h = f) * (proj2 o h = g))%type -> <(f, g)> = h :=
  projT3 (liftProduct f g).

Theorem productAppDistrib {X Y A : set} {f : A --> X} {g : A --> Y} {x : In A} :
  <(f, g)> $ x = <(f $ x, g $ x)>.
Proof.
  assert (p1 : proj1 o (<(f, g)> o x) = f o x).
    rewrite <- oassoc. exact (ocongr (liftProductProj1 f g)).
  assert (p2 : proj2 o (<(f, g)> o x) = g o x).
    rewrite <- oassoc. exact (ocongr (liftProductProj2 f g)).
  symmetry.
  apply liftProductUnique. split; assumption.
Qed.

Definition diagonal (X : set) :
  uniqueT (fun diagonal : X --> X ** X =>
            ((proj1 o diagonal = id X) * (proj2 o diagonal = id X))%type) :=
  liftProduct (id X) (id X).

Definition diagonalFun {X : set} : X --> X ** X := <(id X, id X)>.

Theorem productExt {X Y A : set} {f f' : A --> X} {g g' : A --> Y} :
  <(f, g)> = <(f', g')> <-> (f = f') /\ (g = g').
Proof.
  split; intros H.
  2: {
    destruct H; subst; reflexivity.
  }
  split.
  - apply (@ocongl A (X ** Y) X _ _ proj1) in H.
    repeat rewrite (liftProductProj1) in H. exact H.
  - apply (@ocongl A (X ** Y) Y _ _ proj2) in H.
    repeat rewrite (liftProductProj2) in H. exact H.
Qed.

Definition times {X Y X' Y' : set} (f : X --> X') (g : Y --> Y') : X ** Y --> X' ** Y' :=
  <(f o proj1, g o proj2)>.

Notation "f '.*.' g" := (times f g) (at level 30).

Theorem timesAppDistrib {X Y X' Y' : set} {f : X --> X'} {g : Y --> Y'} {x : In X} {y : In Y} :
  (f .*. g) $ <(x, y)> = <(f $ x, g $ y)>.
Proof.
  unfold apply.
  assert (p1 : proj1 o ((f .*. g) o <( x, y )>) = f o x).
    unfold times.
    rewrite <- oassoc, (liftProductProj1 (f o proj1) (g o proj2)),
      oassoc, (liftProductProj1 x y).
    reflexivity.
  assert (p2 : proj2 o ((f .*. g) o <( x, y )>) = g o y).
    unfold times.
    rewrite <- oassoc, (liftProductProj2 (f o proj1) (g o proj2)),
      oassoc, (liftProductProj2 x y).
    reflexivity.
  symmetry.
  apply liftProductUnique; split; assumption.
Qed.

Theorem productEta {X Y A : set} {p : A --> X ** Y} : p = <( proj1 o p, proj2 o p )>.
Proof.
  symmetry. apply liftProductUnique; split; reflexivity.
Qed.

Theorem productStructure {X Y : set} (p : In (X ** Y)) :
  {x : In X & {y : In Y & p = <(x, y)>}}.
Proof.
  exists (proj1 o p).
  exists (proj2 o p).
  apply productEta.
Qed.

Theorem productAssoc {X Y Z : set} : (X ** Y) ** Z ~= X ** (Y ** Z).
Proof.
  exists <(proj1 o proj1, (proj2 .*. id Z))>.
  exists <((id X .*. proj1), proj2 o proj2)>.
  assert (oi1 : forall {x : In X} {y : In Y} {z : In Z},
               (<(proj1 o proj1, proj2 .*. id Z)> $ <(<( x, y )>, z)>) =
                <(x, <( y, z )>)>).
    intros x y z.
    rewrite productAppDistrib, timesAppDistrib.
    unfold apply.
    rewrite liftProductProj2, idleft, oassoc, liftProductProj1, liftProductProj1.
    reflexivity.
  assert (oi2 : forall {x : In X} {y : In Y} {z : In Z},
               (<(id X .*. proj1, proj2 o proj2)> $ <(x, <( y, z )>)>) =
                <(<( x, y )>, z)>).
    intros x y z.
    rewrite productAppDistrib, timesAppDistrib.
    unfold apply.
    rewrite idleft, liftProductProj1, oassoc, liftProductProj2, liftProductProj2.
    reflexivity.
  split; apply Ext; intros triple.
  - destruct (productStructure triple) as [xy [z t]].
    destruct (productStructure xy) as [x [y pr]].
    rewrite pr in t.
    subst.
    unfold apply. rewrite oassoc.
    rewrite oi1, oi2, idleft. reflexivity.
  - destruct (productStructure triple) as [x [yz t]].
    destruct (productStructure yz) as [y [z pr]].
    rewrite pr in t.
    subst.
    unfold apply. rewrite oassoc.
    rewrite oi2, oi1, idleft. reflexivity.
Qed.

Theorem productComm {X Y : set} : X ** Y ~= Y ** X.
Proof.
  exists <(proj2, proj1)>.
  exists <(proj2, proj1)>.
  assert (oi : forall {X Y : set} {x : In X} {y : In Y},
                <(proj2, proj1)> $ <(x, y)> = <(y, x)>).
    intros A B x y.
    rewrite productAppDistrib. unfold apply.
    rewrite liftProductProj1, liftProductProj2. reflexivity.
  split; apply Ext; intros pr;
  destruct (productStructure pr) as [e1 [e2 h]]; subst;
  unfold apply;
  rewrite idleft, oassoc; repeat rewrite oi; reflexivity.
Qed.

Theorem product1l {X : set} : X ** 1 ~= X.
Proof.
  exists proj1.
  exists <(id X, terminal X)>.
  split.
  2: apply liftProductProj1.
  apply Ext.
  intros x1.
  destruct (productStructure x1) as [x [one h]].
  rewrite (terminalStructure one) in h.
  subst.
  unfold apply.
  rewrite idleft, oassoc, liftProductProj1, productAppDistrib.
  unfold apply.
  rewrite idleft.
  rewrite (terminalStructure (terminal X o x)).
  reflexivity.
Qed.

Theorem product1r {X : set} : 1 ** X ~= X.
Proof.
  apply (isoTrans (X ** 1)).
  apply productComm.
  apply product1l.
Qed.
