(* There exist sets, functions, composition, identity such that they form a monoid. *)

Axiom set : Type.

Declare Scope set_scope.

Open Scope set_scope.

Axiom Fun : set -> set -> Type.

Declare Scope fun_scope.

Open Scope fun_scope.

Notation "X '-->' Y" := (Fun X Y) (at level 80) : fun_scope.

Definition dom {X Y : set} (f : X --> Y) : set := X.

Definition cod {X Y : set} (f : X --> Y) : set := Y.

Axiom comp : forall {X Y Z : set} (g : Y --> Z) (f : X --> Y), X --> Z.

Notation "g 'o' f" := (comp g f) (at level 61, right associativity) : fun_scope.

Theorem ocong {X Y Z : set} {f h : X --> Y} {g i : Y --> Z} (h1 : f = h) (h2 : g = i) :
  g o f = i o h.
Proof.
  rewrite h1, h2. reflexivity.
Qed.

Theorem ocongl {X Y Z : set} {f h : X --> Y} (g : Y --> Z) (h1 : f = h) :
  g o f = g o h.
Proof.
  exact (ocong h1 (eq_refl)).
Qed.

Theorem ocongr {X Y Z : set} (f : X --> Y) {g i : Y --> Z} (h2 : g = i) :
  g o f = i o f.
Proof.
  exact (ocong (eq_refl) h2).
Qed.

Axiom id : forall (X : set), X --> X.

Axiom oassoc : forall {X Y Z W : set} (h : Z --> W) (g : Y --> Z) (f : X --> Y),
  h o (g o f) = (h o g) o f.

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
  rewrite <- (idright g), <- fg'id, oassoc, gfid.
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
  split; rewrite <- oassoc.
  - rewrite oassoc with (h := ginv), ginvg, idleft. exact finvf.
  - rewrite oassoc with (h := f), ffinv, idleft. exact gginv.
Defined.

Definition invinv {X Y : set} (f : X --> Y) (finv : inv f) : inv (inverse f finv).
Proof.
  destruct finv as [finv [finvf ffinv]].
  simpl.
  apply MkInv with (inverse := f).
  split; assumption.
Defined.

Definition iso (X Y : set) := {f : X --> Y & {g : Y --> X & g == f ^-1}}.

Notation "X '~=' Y" := (iso X Y) (at level 40).

Definition isoTo {X Y : set} (i : X ~= Y) : X --> Y := projT1 i.

Definition isoFrom {X Y : set} (i : X ~= Y) : Y --> X := projT1 (projT2 i).

Definition isoFromTo {X Y : set} (i : X ~= Y) : isoFrom i o isoTo i = id X :=
  fst (projT2 (projT2 i)).

Definition isoToFrom {X Y : set} (i : X ~= Y) : isoTo i o isoFrom i = id Y :=
  snd (projT2 (projT2 i)).

Definition isoRefl {X : set} : X ~= X.
Proof.
  exists (id X). exists (id X).
  split; exact (idleft (id X)).
Defined.

Definition isoSymm {X Y : set} : X ~= Y -> Y ~= X.
Proof.
  intros [f [finv [finvf ffinv]]].
  exists finv. exists f.
  split; assumption.
Defined.

Definition isoTrans {X Z : set} (Y : set)  : X ~= Y -> Y ~= Z -> X ~= Z.
Proof.
  intros [f [finv [finvf ffinv]]] [g [ginv [ginvg gginv]]].
  exists (g o f). exists (finv o ginv).
  split; rewrite <- oassoc.
  - rewrite oassoc with (h := ginv), ginvg, idleft. exact finvf.
  - rewrite oassoc with (h := f), ffinv, idleft. exact gginv.
Defined.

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

Notation "1" := Terminal : set_scope.

Definition terminal (X : set) : X --> 1 :=
  match TerminalUP X with
  | existT _ t _ => t
  end.

Definition terminalUnique {X : set} : forall (t' : X --> 1), terminal X = t' :=
  match TerminalUP X  with
  | existT _ t up => fun t' => eq_trans (eq_sym (up (terminal X))) (up t')
  end.

Theorem TerminalIso {T : set} (T1 : 1 ~= T) : isTerminal T.
Proof.
  intros X.
  destruct T1 as [t [bang [bangt tbang]]].
  exists (t o terminal X).
  intros t'.
  rewrite (terminalUnique (bang o t')), oassoc, tbang. apply idleft.
Qed.

Theorem TerminalUTI {T : set} (Tt : isTerminal T) : 1 ~= T.
Proof.
  destruct (Tt 1) as [t uniq].
  exists t. exists (terminal T).
  split.
  - rewrite <- (terminalUnique (terminal T o t)).
    exact (terminalUnique (id 1)).
  - set (oi := uniqueness12 (Tt T)).
    destruct oi as [t' uniq'].
    exact (uniq' (t o terminal T) (id T)).
Qed.

(* Functions are determined on their effects on the elements. *)

Definition In (X : set) := 1 --> X.

Definition apply {X Y : set} (f : X --> Y) (x : In X) : In Y := f o x.

Notation "f '$' x" := (apply f x) (at level 65, right associativity) : fun_scope.

Theorem idapply {X : set} {x : In X} : id X $ x = x.
Proof. apply idleft. Qed.

Theorem oapply {X Y Z : set} {g : Y --> Z} {f : X --> Y} {x : In X} :
  g o f $ x = g $ f $ x.
Proof. symmetry. apply oassoc. Qed.

Theorem applyo {X Y Z : set} {g : Y --> Z} {f : X --> Y} {x : In X} :
  g o f $ x = g o (f o x).
Proof. unfold apply. rewrite oassoc. reflexivity. Qed.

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
      rewrite <- oassoc, uniq2, idleft, idright.
      reflexivity.
Qed.

Theorem terminalSingleton : isSingleton 1.
Proof.
  exists (id 1). intros star. transitivity (terminal 1); try apply terminalUnique.
  symmetry. apply terminalUnique.
Qed.

Theorem terminalStructure (t : In 1) : t = id 1.
Proof.
   exact (eq_trans (eq_sym (terminalUnique t)) (terminalUnique (id 1))).
Qed.

(* There exists an empty set. *)

Definition isEmpty (X : set) := In X -> False.

Axiom Empty : set.

Axiom EmptyP : isEmpty Empty.

Notation "0" := Empty : set_scope.

(* For every two sets there exists a product. *)

Definition uniqueT {A : Type} (P : A -> Type) : Type :=
  {x : A & P x & forall x' : A, P x' -> x = x'}.

Definition uProjT1 {A : Type} {P : A -> Type} (u : uniqueT P) : A :=
  projT1 (sigT_of_sigT2 u).

Definition uProjT2 {A : Type} {P : A -> Type} (u : uniqueT P) : P (uProjT1 u) :=
  projT2 (sigT_of_sigT2 u).

Definition uProjT3 {A : Type} {P : A -> Type} (u : uniqueT P) :
  forall x' : A, P x' -> uProjT1 u = x' :=
  projT3 u.

Definition preproduct (X Y P : set) : Type := (P --> X) * (P --> Y).

Definition isProduct {X Y P : set} (p : preproduct X Y P) :=
  forall (A : set) (f : A --> X) (g : A --> Y),
    uniqueT (fun u : A --> P => ((fst p o u = f) * (snd p o u = g))%type).

Axiom Product : set -> set -> set.

Notation "X '**' Y" := (Product X Y) (at level 35) : set_scope.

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
    + rewrite oassoc, h1. exact u1.
    + rewrite oassoc, h2. exact u2.
    + intros u' [u'1 u'2].
      specialize (uniq (jinv o u')).
      assert (i1 : px o (jinv o u') = f).
        rewrite oassoc, h3. exact u'1.
      assert (i2 : py o (jinv o u') = g).
        rewrite oassoc, h4. exact u'2.
      specialize (uniq (i1, i2)).
      rewrite uniq, oassoc, jjinv. apply idleft.
  - exists (jinv o u). split.
    + rewrite oassoc, h3. exact u1.
    + rewrite oassoc, h4. exact u2.
    + intros u' [u'1 u'2].
      specialize (uniq (j o u')).
      assert (i1 : p'x o (j o u') = f).
        rewrite oassoc, h1. exact u'1.
      assert (i2 : p'y o (j o u') = g).
        rewrite oassoc, h2. exact u'2.
      specialize (uniq (i1, i2)).
      rewrite uniq, oassoc, jinvj. apply idleft.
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
      assert (oi1 : px o (p'p o pp') = px). rewrite oassoc, p'p1. exact pp'1.
      assert (oi2 : py o (p'p o pp') = py). rewrite oassoc, p'p2. exact pp'2.
      exact (ppuniq (oi1, oi2)).
    exact (eq_trans (eq_sym ppoi) ppid).
  - assert (p'p'id : p'p' = id P'). exact (p'p'uniq (id P') ((idright p'x), (idright p'y))).
    assert (p'p'oi : p'p' = pp' o p'p).
      specialize (p'p'uniq (pp' o p'p)).
      assert (oi1 : p'x o (pp' o p'p) = p'x). rewrite oassoc, pp'1. exact p'p1.
      assert (oi2 : p'y o (pp' o p'p) = p'y). rewrite oassoc, pp'2. exact p'p2.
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

Notation "'<(' f ',' g ')>'" := (uProjT1 (liftProduct f g)) : fun_scope.

Definition liftProductProj1 {X Y A : set} (f : A --> X) (g : A --> Y) :
  proj1 o <(f, g)> = f := fst (uProjT2 (liftProduct f g)).

Definition liftProductProj2 {X Y A : set} (f : A --> X) (g : A --> Y) :
  proj2 o <(f, g)> = g := snd (uProjT2 (liftProduct f g)).

Definition liftProductUnique {X Y A : set} (f : A --> X) (g : A --> Y) :
  forall (h : A --> X ** Y), ((proj1 o h = f) * (proj2 o h = g))%type -> <(f, g)> = h :=
  uProjT3 (liftProduct f g).

Theorem productoDistrib {X Y A B : set} {f : A --> X} {g : A --> Y} {p : B --> A} :
  <(f, g)> o p = <(f o p, g o p)>.
Proof.
  assert (p1 : proj1 o (<(f, g)> o p) = f o p).
    rewrite oassoc. exact (ocongr _ (liftProductProj1 f g)).
  assert (p2 : proj2 o (<(f, g)> o p) = g o p).
    rewrite oassoc. exact (ocongr _ (liftProductProj2 f g)).
  symmetry.
  apply liftProductUnique. split; assumption.
Qed.

Theorem productAppDistrib {X Y A : set} {f : A --> X} {g : A --> Y} {x : In A} :
  <(f, g)> $ x = <(f $ x, g $ x)>.
Proof.
  apply productoDistrib.
Qed.

Definition diagonal {X : set} : X --> X ** X := <(id X, id X)>.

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

Notation "f '***' g" := (times f g) (at level 62) : fun_scope.

Theorem timesoDistrib {X Y X' Y' A : set} {f : X --> X'} {g : Y --> Y'} {p : A --> X} {q : A --> Y} :
  (f *** g) o <(p, q)> = <(f o p, g o q)>.
Proof.
  unfold apply.
  assert (p1 : proj1 o ((f *** g) o <(p, q)>) = f o p).
    unfold times.
    rewrite oassoc, (liftProductProj1 (f o proj1) (g o proj2)),
      <- oassoc, (liftProductProj1 p q).
    reflexivity.
  assert (p2 : proj2 o ((f *** g) o <(p, q)>) = g o q).
    unfold times.
    rewrite oassoc, (liftProductProj2 (f o proj1) (g o proj2)),
      <- oassoc, (liftProductProj2 p q).
    reflexivity.
  symmetry.
  apply liftProductUnique; split; assumption.
Qed.

Theorem timesAppDistrib {X Y X' Y' : set} {f : X --> X'} {g : Y --> Y'} {x : In X} {y : In Y} :
  (f *** g) $ <(x, y)> = <(f $ x, g $ y)>.
Proof.
  apply timesoDistrib.
Qed.

Theorem productEta {X Y A : set} {p : A --> X ** Y} : p = <( proj1 o p, proj2 o p )>.
Proof.
  symmetry. apply liftProductUnique; split; reflexivity.
Qed.

Theorem productEta' {X Y : set} : id (X ** Y) = <(proj1, proj2)>.
Proof.
  rewrite (productEta (p := id (X ** Y))); repeat rewrite idright; reflexivity.
Qed.

Theorem productStructure {X Y : set} (p : In (X ** Y)) :
  {x : In X & {y : In Y & p = <(x, y)>}}.
Proof.
  exists (proj1 o p).
  exists (proj2 o p).
  apply productEta.
Qed.

Theorem timesotimes {X Y X' Y' X'' Y'' : set}
  {f : X --> X'} {g : Y --> Y'} {f' : X' --> X''} {g' : Y' --> Y''} :
  (f' *** g') o (f *** g) = (f' o f *** g' o g).
Proof.
  apply Ext. intros pr.
  destruct (productStructure pr) as [x [y eq]].
  subst.
  unfold apply. rewrite <- oassoc.
  repeat rewrite timesAppDistrib. repeat rewrite oapply.
  reflexivity.
Qed.

Theorem idtimesid {X Y : set} : (id X *** id Y) = id (X ** Y).
Proof.
  apply Ext. intros pr.
  destruct (productStructure pr) as [x [y eq]].
  subst.
  unfold apply. rewrite timesAppDistrib. unfold apply. repeat rewrite idleft.
  reflexivity.
Qed.

Definition productAssociatelr {X Y Z : set} : (X ** Y) ** Z --> X ** (Y ** Z) :=
  <(proj1 o proj1, (proj2 *** id Z))>.

Definition productAssociaterl  {X Y Z : set} : X ** (Y ** Z) --> (X ** Y) ** Z :=
  <((id X *** proj1), proj2 o proj2)>.

Definition productAssoc {X Y Z : set} : (X ** Y) ** Z ~= X ** (Y ** Z).
Proof.
  exists productAssociatelr.
  exists productAssociaterl.
  assert (oi1 : forall {x : In X} {y : In Y} {z : In Z},
               (<(proj1 o proj1, proj2 *** id Z)> $ <(<( x, y )>, z)>) =
                <(x, <( y, z )>)>).
    intros x y z.
    rewrite productAppDistrib, timesAppDistrib.
    unfold apply.
    rewrite liftProductProj2, idleft, <- oassoc, liftProductProj1, liftProductProj1.
    reflexivity.
  assert (oi2 : forall {x : In X} {y : In Y} {z : In Z},
               (<(id X *** proj1, proj2 o proj2)> $ <(x, <( y, z )>)>) =
                <(<( x, y )>, z)>).
    intros x y z.
    rewrite productAppDistrib, timesAppDistrib.
    unfold apply.
    rewrite idleft, liftProductProj1, <- oassoc, liftProductProj2, liftProductProj2.
    reflexivity.
  split; apply Ext; intros triple.
  - destruct (productStructure triple) as [xy [z t]].
    destruct (productStructure xy) as [x [y pr]].
    rewrite pr in t.
    subst.
    rewrite idapply, oapply.
    rewrite oi1, oi2. reflexivity.
  - destruct (productStructure triple) as [x [yz t]].
    destruct (productStructure yz) as [y [z pr]].
    rewrite pr in t.
    subst.
    rewrite idapply, oapply.
    rewrite oi2, oi1. reflexivity.
Defined.

Definition productSwap {X Y : set} : X ** Y --> Y ** X := <(proj2, proj1)>.

Definition productComm {X Y : set} : X ** Y ~= Y ** X.
Proof.
  exists productSwap.
  exists productSwap.
  assert (oi : forall {X Y : set} {x : In X} {y : In Y},
                <(proj2, proj1)> $ <(x, y)> = <(y, x)>).
    intros A B x y.
    rewrite productAppDistrib. unfold apply.
    rewrite liftProductProj1, liftProductProj2. reflexivity.
  split; apply Ext; intros pr;
  destruct (productStructure pr) as [e1 [e2 h]]; subst;
  rewrite idapply, oapply;
  repeat rewrite oi; reflexivity.
Defined.

Definition product1rFromTo {X : set} : <( id X, terminal X )> o proj1 = id (X ** 1).
Proof.
  apply Ext. intros pr. destruct (productStructure pr) as [x [y eq]]. subst.
  rewrite (terminalStructure y).
  rewrite idapply, applyo, liftProductProj1, productoDistrib.
  rewrite idleft, (terminalStructure (terminal X o x)).
  reflexivity.
Defined.

Definition product1rToFrom {X : set} : proj1 o <( id X, terminal X )> = id X.
Proof.
  apply liftProductProj1.
Defined.

Definition product1lFromTo {X : set} : <( terminal X, id X )> o proj2 = id (1 ** X).
Proof.
  apply Ext. intros pr. destruct (productStructure pr) as [x [y eq]]. subst.
  rewrite (terminalStructure x).
  rewrite idapply, applyo, liftProductProj2, productAppDistrib, idapply.
  rewrite (terminalStructure (terminal X $ y)).
  reflexivity.
Defined.

Definition product1lToFrom {X : set} : proj2 o <( terminal X, id X )> = id X.
Proof.
  apply liftProductProj2.
Defined.

Definition product1r {X : set} : X ** 1 ~= X.
Proof.
  exists proj1.
  exists <(id X, terminal X)>.
  split.
  - apply product1rFromTo.
  - apply product1rToFrom.
Defined.

Definition product1l {X : set} : 1 ** X ~= X.
Proof.
  exists proj2.
  exists <(terminal X, id X)>.
  split.
  - apply product1lFromTo.
  - apply product1lToFrom.
Defined.

(* There exists a set of functions from X to Y, a.k.a. [X , Y] or Y ^ X. *)

Definition isFunSet {X Y : set} (F : set) (eval : F ** X --> Y) :=
  forall (A : set) (q : A ** X --> Y),
  uniqueT (fun curried : A --> F => eval o (curried *** id X) = q).

Axiom FunSet : set -> set -> set.

Notation "Y ^ X" := (FunSet X Y) (at level 30, right associativity).

Notation "[ X , Y ]" := (FunSet X Y).

Axiom eval : forall {X Y : set}, [X , Y] ** X --> Y.

Axiom FunSetUP : forall (X Y : set), isFunSet [X , Y] eval.

Definition funSetUP {X Y : set} :
  forall (A : set) (f : A ** X --> Y),
  uniqueT (fun curried : A --> [X , Y] => eval o (curried *** id X) = f) :=
  FunSetUP X Y.

Definition curry {X Y A : set} (f : A ** X --> Y) : A --> [X , Y] :=
  uProjT1 (funSetUP A f).

Definition curryUP {X Y A : set} (f : A ** X --> Y) : eval o (curry f *** id X) = f :=
  uProjT2 (funSetUP A f).

Definition curryUnique {X Y A : set} (f : A ** X --> Y) :
  forall curried' : A --> [X , Y], eval o (curried' *** id X) = f -> curry f = curried' :=
  uProjT3 (funSetUP A f).

Definition uncurry {X Y A : set} (f : A --> [X , Y]) : A ** X --> Y :=
  eval o (f *** id X).

Theorem uncurrycurry {X Y A : set} (f : A ** X --> Y) : uncurry (curry f) = f.
Proof.
  unfold uncurry.
  exact (curryUP f).
Qed.

Theorem curryuncurry {X Y A : set} (f : A --> [X , Y]) : curry (uncurry f) = f.
Proof.
  unfold uncurry.
  apply curryUnique.
  reflexivity.
Qed.

Theorem applyuncurry {X Y A : set}
  {f : A ** X --> Y} {f' : A --> [X , Y]} (p : f' = curry f) : uncurry f' = f.
Proof.
  rewrite p.
  apply uncurrycurry.
Qed.

Theorem applycurry {X Y A : set}
  {f : A ** X --> Y} {f' : A --> [X , Y]} (p : f = uncurry f') : curry f = f'.
Proof.
  rewrite p.
  apply curryuncurry.
Qed.

Definition funSetIso {X Y F F' : set}
  (e : F ** X --> Y) (e' : F' ** X --> Y) :=
  {j : F --> F' & {jinv : inv j & (e' o (j *** id X) = e) *
                                  (e o (inverse j jinv *** id X) = e')}}.

Theorem FunSetIso {X Y F F' : set} {e : F ** X --> Y} {e' : F' ** X --> Y}
  (iso : funSetIso e e') : isFunSet F e <--> isFunSet F' e'.
Proof.
  destruct iso as [j [[jinv [jinvj jjinv]] [h1 h2]]].
  split; intros H; unfold isFunSet in *; intros A q.
  - destruct (H A q) as [af h uniq].
    simpl in *.
    exists (j o af).
    rewrite <- h2, <- oassoc, timesotimes, oassoc, jinvj, idleft, idleft.
    exact h.
    intros jaf' h'.
    specialize (uniq (jinv o jaf')).
    assert (oi : e o (jinv o jaf' *** id X) = q).
      rewrite <- h1, <- oassoc, timesotimes, oassoc, jjinv, idleft, idleft. exact h'.
    specialize (uniq oi).
    rewrite uniq, oassoc, jjinv. apply idleft.
  - destruct (H A q) as [af' h' uniq'].
    simpl in *.
    exists (jinv o af').
    rewrite <- h1, <- oassoc, timesotimes, oassoc, jjinv, idleft, idleft.
    exact h'.
    intros jaf h.
    specialize (uniq' (j o jaf)).
    assert (oi' : e' o (j o jaf *** id X) = q).
      rewrite <- h2, <- oassoc, timesotimes, oassoc, jinvj, idleft, idleft. exact h.
    specialize (uniq' oi').
    rewrite uniq', oassoc, jinvj. apply idleft.
Qed.

Theorem FunSetUTI {X Y F F' : set} {e : F ** X --> Y} {e' : F' ** X --> Y}
  (funF : isFunSet F e) (funF' : isFunSet F' e') : funSetIso e e'.
Proof.
  unfold isFunSet in *. unfold funSetIso.
  destruct (funF F' e') as [f'f f'fp f'funiq].
  destruct (funF' F e) as [ff' ff'p ff'uniq].
  exists ff'.
  refine (let ff'inv := MkInv ff' f'f _ in _).
  Unshelve.
  2: {
    destruct (funF F e) as [ff ffp ffuniq].
    destruct (funF' F' e') as [f'f' f'f'p f'f'uniq].
    split.
    - assert (ffid : ff = id F).
        exact (ffuniq (id F) (eq_trans (ocongl e (idtimesid)) (idright e))).
      assert (oi : e o ((f'f o ff') *** id X) = e).
        rewrite <- (@idleft X X (id X)), <- timesotimes, oassoc, f'fp. exact ff'p.
      assert (ffoi := ffuniq _ oi).
        exact (eq_trans (eq_sym ffoi) ffid).
    - assert (f'f'id : f'f' = id F').
        exact (f'f'uniq (id F') (eq_trans (ocongl e' (idtimesid)) (idright e'))).
      assert (oi : e' o ((ff' o f'f) *** id X) = e').
        rewrite <- (@idleft X X (id X)), <- timesotimes, oassoc, ff'p. exact f'fp.
      assert (f'f'oi := f'f'uniq _ oi).
        exact (eq_trans (eq_sym f'f'oi) f'f'id).
  }
  exists ff'inv. split; assumption.
Qed.

Theorem FunSetUTI' {X Y F F' : set}
  {e : F ** X --> Y} {e' : F' ** X --> Y}
  (funF : isFunSet F e) (funF' : isFunSet F' e') : F ~= F'.
Proof.
  destruct (FunSetUTI funF funF') as [ff' [[f'f [h1 h2]] _]].
  exists ff'. exists f'f. split; assumption.
Qed.

Theorem FunSetUTI'' {X Y F F' : set}
  (e : F ** X --> Y) (funF : isFunSet F e) : [X , Y] ~= F.
Proof.
  exact (FunSetUTI' funSetUP funF).
Qed.

Definition internalise {X Y : set} (f : X --> Y) : In [X , Y] :=
  curry (f o proj2).

Definition externalise {X Y : set} (f : In [X , Y]) : X --> Y :=
  uncurry f o <(terminal X, id X)>.

Theorem externaliseinternalise {X Y : set} (f : X --> Y) : externalise (internalise f) = f.
Proof.
  unfold externalise. unfold internalise.
  rewrite uncurrycurry, <- oassoc, liftProductProj2. apply idright.
Qed.

Theorem internaliseexternalise {X Y : set} (f : In [X , Y]) : internalise (externalise f) = f.
Proof.
  unfold externalise. unfold internalise.
  rewrite <- oassoc.
  rewrite product1lFromTo, idright. apply curryuncurry.
Qed.

Theorem applyexternalise {X Y : set}
  {f : X --> Y} {f' : In [X , Y]} (p : f' = internalise f) : externalise f' = f.
Proof.
  rewrite p.
  apply externaliseinternalise.
Qed.

Theorem applyinternalise {X Y : set}
  {f : X --> Y} {f' : In [X , Y]} (p : f = externalise f') : internalise f = f'.
Proof.
  rewrite p.
  apply internaliseexternalise.
Qed.

Definition InternalHom := FunSet.

Definition isInternalHom {X Y : set} (F : set) (eval : F ** X --> Y) := isFunSet F eval.

Definition InternalHomUP (X Y : set) := FunSetUP X Y.

Definition internalHomUP {X Y : set} := @funSetUP X Y.

Definition internalHomIso {X Y F F' : set}
  (e : F ** X --> Y) (e' : F' ** X --> Y) := funSetIso e e'.

Theorem InternalHomIso {X Y F F' : set} {e : F ** X --> Y} {e' : F' ** X --> Y}
  (iso : funSetIso e e') : isInternalHom F e <--> isInternalHom F' e'.
Proof. exact (FunSetIso iso). Qed.

Theorem InternalHomUTI {X Y F F' : set} {e : F ** X --> Y} {e' : F' ** X --> Y}
  (homF : isInternalHom F e) (homF' : isInternalHom F' e') : internalHomIso e e'.
Proof. exact (FunSetUTI homF homF'). Qed.

Definition homRight {X Y Y' : set} (g : Y --> Y') : [X , Y] --> [X , Y'] :=
  curry (g o eval).

Notation "'homr[' X , g ]" := (@homRight X _ _ g).

Definition homRightUP {X Y Y' : set} (g : Y --> Y') :
  forall f : In [X , Y], homr[X , g] $ f = internalise (g o externalise f).
Proof.
  intros f.
  symmetry.
  apply applyinternalise.
  unfold externalise. unfold uncurry. unfold apply.
  assert (oi : (homr[X , g] *** id X) o (f *** id X) = (homr[X , g] o f *** id X)).
    rewrite timesotimes, idleft. reflexivity.
  rewrite <- oi, (@oassoc _ _ _ _ _ _ (f *** id X)).
  unfold homRight. rewrite curryUP. repeat rewrite <- oassoc.
  reflexivity.
Defined.

Definition homRightUnique {X Y Y' : set} (g : Y --> Y') :
  forall lifted' : [X , Y] --> [X , Y'],
    (forall f : In [X , Y], lifted' $ f = internalise (g o externalise f)) ->
    homr[X , g] = lifted'.
Proof.
  intros lifted' lifted'UP.
  apply Ext. intros f.
  rewrite (homRightUP g).
  symmetry.
  apply lifted'UP.
Defined.

Definition homRightUniqueT {X Y Y' : set} (g : Y --> Y') :
  uniqueT (fun lifted : [X , Y] --> [X , Y'] =>
    forall f : In [X , Y], lifted $ f = internalise (g o externalise f)).
Proof.
  exists (homr[X , g]).
  apply homRightUP.
  apply homRightUnique.
Defined.

Definition homLeft {X X' Y : set} (g : X --> X') : [X' , Y] --> [X , Y] :=
  curry (eval o (id [X' , Y] *** g)).

Notation "'homl[' g , Y ]" := (@homLeft _ _ Y g).

Theorem homLeftUP {X X' Y : set} (g : X --> X') :
  forall f : In [X' , Y], homl[g , Y] $ f = internalise (externalise f o g).
Proof.
  intros f.
  symmetry.
  apply applyinternalise.
  unfold externalise. unfold uncurry. unfold apply.
  assert (oi : (homl[g , Y] *** id X) o (f *** id X) = (homl[g , Y] o f *** id X)).
    rewrite timesotimes, idleft. reflexivity.
  rewrite <- oi, (@oassoc _ _ _ _ _ _ (f *** id X)).
  unfold homLeft. rewrite curryUP. rewrite <- (@oassoc _ _ _ _ _ _ (f *** id X)).
  rewrite timesotimes, idleft, idright.
  repeat rewrite <- oassoc.
  rewrite productoDistrib. repeat rewrite timesoDistrib, idleft.
  rewrite idright.
  rewrite (terminalUnique (terminal X' o g)).
  reflexivity.
Qed.

Theorem homLeftUnique {X X' Y : set} (g : X --> X') :
  forall lifted' : [X' , Y] --> [X , Y],
    (forall f : In [X' , Y], lifted' $ f = internalise (externalise f o g)) ->
    homl[g , Y] = lifted'.
Proof.
  intros lifted' lifted'UP.
  apply Ext. intros f.
  rewrite (homLeftUP g).
  symmetry.
  apply lifted'UP.
Qed.

Definition homLeftUniqueT {X X' Y : set} (g : X --> X') :
  uniqueT (fun lifted : [X' , Y] --> [X , Y] =>
    forall f : In [X' , Y], lifted $ f = internalise (externalise f o g)).
Proof.
  exists (homl[g , Y]).
  apply homLeftUP.
  apply homLeftUnique.
Defined.

Definition funSetProductDistribute {X Y Z : set} : (Y ** Z) ^ X --> Y ^ X ** Z ^ X :=
  <(homr[X, proj1], homr[X, proj2])>.

Definition funSetProductFactor {X Y Z : set} : Y ^ X ** Z ^ X --> (Y ** Z) ^ X :=
  curry ((eval *** eval) o
         productAssociaterl o
         (id _ *** productSwap o productAssociaterl) o
         productAssociatelr o
         (id _ *** diagonal)).

Theorem funSetProductDistrib {X Y Z : set} : (Y ** Z) ^ X ~= Y ^ X ** Z ^ X.
Proof.
  exists funSetProductDistribute.
  exists funSetProductFactor.
  split; unfold funSetProductDistribute; unfold funSetProductFactor;
  apply Ext; intros q; rewrite idapply, oapply.
  - rewrite productAppDistrib. repeat rewrite homRightUP.
    unfold diagonal, productAssociatelr, productAssociaterl, productSwap.
Admitted.
