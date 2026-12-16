include "Ownership.dfy"
include "Bound.dfy"
include "Ownership-Flatten.dfy"
include "Set-Lemmata.dfy"



predicate springbank(oa : Owner, ob : Owner) : (rv : bool)
  requires AllReady(flatten(oa))
  requires AllReady(flatten(ob))
      {forall b <- ob, bb <- b.AMFO :: exists a <- oa, aa <- a.AMFO :: aa == bb}


lemma SPRINGBANK0(oa : Owner, ob : Owner)
  requires AllReady(flatten(oa))
  requires AllReady(flatten(ob))
  requires forall b <- ob, bb <- b.AMFO :: exists a <- oa, aa <- a.AMFO :: aa == bb
   ensures flatten(oa) >= flatten(ob)
{}

lemma SPRINGBANK1(oa : Owner, ob : Owner)
  requires AllReady(flatten(oa))
  requires AllReady(flatten(ob))
  requires flatten(oa) >= flatten(ob)
   ensures forall b <- ob, bb <- b.AMFO :: exists a <- oa, aa <- a.AMFO :: aa == bb
{}

lemma SPRINGBANK2(oa : Owner, ob : Owner)
  requires AllReady(flatten(oa))
  requires AllReady(flatten(ob))
  requires springbank(oa,ob)
   ensures flatten(oa) >= flatten(ob)
{}

lemma SPRINGBANK3(oa : Owner, ob : Owner)
  requires AllReady(flatten(oa))
  requires AllReady(flatten(ob))
  requires flatten(oa) >= flatten(ob)
   ensures springbank(oa,ob)
{}

lemma SPRINGBANK4(oa : Owner, ob : Owner)
  requires AllReady(flatten(oa))
  requires AllReady(flatten(ob))
  requires springbank(oa,ob)
   ensures forall b <- ob, bb <- b.AMFO :: exists a <- oa, aa <- a.AMFO :: aa == bb
{}

lemma SPRINGBANK5(oa : Owner, ob : Owner)
  requires AllReady(flatten(oa))
  requires AllReady(flatten(ob))
  requires forall b <- ob, bb <- b.AMFO :: exists a <- oa, aa <- a.AMFO :: aa == bb
   ensures springbank(oa,ob)
{}







lemma GLENMORE(oo : Owner, ob : Owner, co : Owner, cb : Owner, m : Klon)
  //given flattenInFlatten(ob,oo), ensure flattenInFlatten(cb,co)

  requires AllReady(flatten(oo))
  requires AllReady(flatten(ob))
  requires AllReady(flatten(co))
  requires AllReady(flatten(cb))
  requires klonCalid(m)
  requires m.m.Keys >= oo
  requires m.m.Keys >= ob

  requires co == mapThruKlon(oo, m)
  requires cb == mapThruKlon(ob, m)

  //  requires forall o <- ob :: outside(o,m.o)  //OPTION bound can't be INSIDE the main clone??

  requires flatten(oo) >= flatten(ob)

  ensures flattenInFlatten(ob,oo)

  ensures flattenInFlatten(cb,co)
  ensures flatten(co) >= flatten(cb)
{
  assert flatten(oo) >= flatten(ob);

  forall k <- ob ensures (objectInFlatten(k,oo) && objectInFlatten(m.m[k],co))
  {
    assert objectInFlatten(k,oo);
    assert co == mapThruKlon(oo, m);
    var v := m.m[k];
    assert v in cb by { assert cb == mapThruKlon(ob,m); }
    assert v in flatten(cb);

    if (k in oo) { //we're done this k
      assert v in co;
      assert objectInFlatten(v,co);
    } else {

      assert k !in oo;
      assert exists o <- oo :: objectInFlatten(k,o.owner);
      var o :| (o in oo) && objectInFlatten(k,o.owner);
      assert m.objectInKlon(o);

      assert o in flatten(oo);
      assert k in flatten(o.owner);
      BUNKY(k,o.owner);
      assert o.AMFO > o.AMFX == flatten(o.owner);
      assert k in o.AMFO;

      var c := m.m[o];
      assert k != o;
      assert k in flatten(o.owner);
      assert k in o.AMFO;
      // assert v in flatten(c.owner);
      // assert v in c.AMFO;
      assert v != c;

      assert k in flatten(ob);
      assert v in flatten(cb);
      // assert c in flatten(cb);
      assert o in flatten(oo);
      assert c in flatten(co);

      BENMORE(k, v, o, c, oo, ob, co, cb, m);

      assert v in flatten(co);
//      assert v in c.AMFO;

      assert objectInFlatten(v,co);
      assert objectInFlatten(m.m[k],co);
    } // end else (k != oo)
  } //end forall k

  assert flattenInFlatten(cb,co);
}


lemma KVOCM(k : Object, v : Object, o : Object, c : Object, m : Klon)
 //have broken this with the latest edits

  //k - element of "bound" (flatten ob) that we are looking for
  //v - element of clone bound v = m.m[k]
  //o - element of "owner we are currently working up"
  //c - corrresponding element of "clone bound - c == m.m[o]"
  decreases o.AMFO

  requires k.Ready()
  requires v.Ready()
  requires o.Ready()
  requires c.Ready()

  requires klonCalid(m)
  requires klonIdentity(k,v,m)
  requires m.objectInKlon(k)
  requires m.objectInKlon(o)

  requires v == m.m[k]
  requires c == m.m[o]

  requires klonLine(k,v,m)
  requires klonLine(o,c,m)

  requires inside(o,k)
   ensures inside(c,v)
//   ensures flatten()///who the FUCK KNOWA

//   requires o in k.owner
//     ensures objectInFlatten(o,k.owner)
//     ensures strictlyInside(k,o)
  {
if (k == o) {
  assert v == c;
  assert o.AMFO == k.AMFO;
  return;
  }

  if (k == m.o) {
    assert (k != v);
    assert k == m.o;
    assert (v == m.c);
    assert (v.owner == m.clowner);
    assert (v.bound == m.clbound);
///////////////////////////////////////////////////
    assert forall ooo <- k.owner :: outside(ooo,k);
    assert forall ooo <- k.owner ::  inside(k,ooo);
    assert strictlyInside(k,o);
    assert outside(o,m.o);
    assert m.m[o] == o == c;
    assert outside(o,m.c);
    assert o in k.owner; //NEW 15Dec2026
    assert strictlyInside(k,o);
    assert c in k.owner;
    assert inside(c,v);
///////////////////////////////////////////////////
// assert c in v.owner;
// assert c in v.AMFO;
  } else if (outside(k,m.o)) {
    assert k != m.o;
    assert m.m[k] == v == k;
    assert (v.bound == k.bound);
    assert (v.owner == k.owner);
    assert o in k.owner;
    assert forall ooo <- k.owner :: outside(ooo,k);
    assert forall ooo <- k.owner :: inside(k,ooo);
    assert strictlyInside(k,o);
    assert outside(o,m.o);
    assert m.m[o] == o == c;
    assert outside(o,m.c);
assert inside(c,v);
assert c in v.owner;
  } else {
      assert not(outside(k, m.o));
      assert not(not(inside(k,m.o)));
      assert inside(k,m.o);

      assert not(k == m.o);
      STRICTLY_COME_INSIDE(k,m.o);
      assert strictlyInside(k, m.o);
      assert (k != v);
      assert (v.bound == mapThruKlon(k.bound, m));
      assert (v.owner == mapThruKlon(k.owner, m));
assert c in v.owner;
  }
// assert c in v.owner;
  }


lemma BENMORE(k : Object,  v : Object, o : Object, c : Object, oo : Owner,  ob : Owner, co : Owner, cb : Owner, m : Klon)
  //k - element of "bound" (flatten ob) that we are looking for
  //v - element of clone bound v = m.m[k]
  //o - element of "owner we are currently working up"
  //c - corrresponding element of "clone bound - v = m.m[o]"
  decreases o.AMFO

  requires k.Ready()
  requires v.Ready()
  requires o.Ready()
  requires c.Ready()

  requires AllReady(flatten(oo))
  requires AllReady(flatten(ob))
  requires AllReady(flatten(co))
  requires AllReady(flatten(cb))

  requires klonCalid(m)
  requires m.m.Keys >= oo
  requires m.m.Keys >= ob

  requires co == mapThruKlon(oo, m)
  requires cb == mapThruKlon(ob, m)

  requires flatten(oo) >= flatten(ob)
  //  requires forall o <- ob :: outside(o,m.o)  //OPTION bound can't be INSIDE the main clone??

  requires k != o
  requires k in o.AMFO   //i,e  inside(o,k)     //or k in ,AMFX - strictlyInside(o,k)
  //requires v in c.AMFO   //i.e. inside(c,v())   //***15Dec2026 New

  requires k !in oo
  requires k in flatten(ob) // thus flatten(oo)
//  requires k in flatten(oo) // thus flatten(oo)
  requires o in flatten(oo) // thus flatten(oo)
  //requires objectInFlatten(k,o.owner)
  requires inside(o,k)

  //  requires v in co  //this is unimagineably WRONG
  requires v == m.m[k]
  requires c == m.m[o]

  requires v in flatten(cb)
  requires o in flatten(oo)
   ensures c in flatten(co)

   ensures flattenInFlatten(ob,oo)

//   ensures v in c.AMFO
//   ensures v in flatten(cb)
  // ensures v in flatten(co)
  // ensures c in flatten(co) //hmmm
  // ensures flattenInFlatten(cb,co)
  // ensures flatten(co) >= flatten(cb)
{
  assert AllReady(oo);
  assert AllReady(ob);
  assert AllReady(co);
  assert AllReady(cb);

  assert c == m.m[o];
//  assert v in c.AMFO;

  // assert k != o;
  // assert k in o.AMFX;
  assert inside(o,k);

//   assert exists p <- o.owner :: inside(p,k);
//   var p :| (p in o.owner) && inside(p,k);

  assert exists p <- o.owner :: k in p.AMFO;
  var p :| (p in o.owner) && k in p.AMFO;

  assert inside(p,k) <==> (k in p.AMFO);

  assert inside(p,k);

  assert c == m.m[o];
  assert p in o.owner;
  assert o.Ready();
  assert AllReady(oo);
  assert o in flatten(oo);
  OwnerInsideFlatten1(oo,o);
  assert o.AMFO <= flatten(oo);
  assert p in flatten(oo);
  assert m.m.Keys >= flatten(oo);
  assert p in m.m.Keys;

  var d := m.m[p];

  assert p in o.owner;
  assert c == m.m[o];

  if (p == m.o) {
    assert (p != d);
    assert (d == m.c);
    assert (d.owner == m.clowner);
    assert (d.bound == m.clbound);
  } else if (outside(p,m.o)) {
    assert p != m.o;
    assert m.m[p] == d == p;
    assert (d.bound == p.bound);
    assert (d.owner == p.owner);
  } else {
      assert not(outside(p, m.o));
      assert not(not(inside(p,m.o)));
      assert inside(p,m.o);

      assert not(p == m.o);
      STRICTLY_COME_INSIDE(p,m.o);
      assert strictlyInside(p, m.o);
    assert (p != d);
    assert (d.bound == mapThruKlon(p.bound, m));
    assert (d.owner == mapThruKlon(p.owner, m));
  } //end p==mo, m.promot  m.p

  //  assert c.owner == mapThruKlon(o.owner,m);
  //  assert d in c.owner;

  if (p == k) { //weesa done?
    assert c == m.m[o];
    assert v == m.m[k];

    assert inside(p,k);
    assert v in flatten(cb);
    assert c in flatten(co);
    return;
  }

  assert k != p;
  assert k in o.AMFX;
//  assert objectInFlatten(k,p.owner);
//  assert d in flatten(co);
//  assert v in d.AMFO;
  assert inside(p,k);
//assert objectInFlatten(k,p.owner);
  BENMORE(k,v,p,d,oo,ob,co,cb,m);
}






lemma OwnerInsideFlatten0(soup : OWNR, o : Object)
  requires isFlat(soup)
  requires o in (soup)
  ensures o.AMFO <= (soup)
{}

lemma OwnerInsideFlatten1(soup : OWNR, o : Object)
  requires AllReady(soup)
  requires o.Ready()
  requires o in flatten(soup)
  ensures o.AMFO <= flatten(soup)
{
  assert isFlat(flatten(soup));
}


lemma {:timeLimit 30} NotGivenLightly(part : Object, soup : Owner)
  //at least one of part's direct owners is on the way to whole.
  requires part.Ready()
  requires forall s <- soup :: s.Ready()
  requires objectInFlatten(part,soup)
  ensures (part in soup) || (exists s : Object <- soup :: objectInFlatten(part,s.owner))
{
  if (part in soup) { return; }

  assert (exists s : Object <- soup :: objectInFlatten(part,s.owner));
}



predicate REALLY_FUCKING_IS_THERE(oo : Owner, k : Object) : (rv : bool)
  decreases flatten(oo)
  requires AllReady(flatten(oo))
  requires k.Ready()

  //  requires k in flatten(oo)
  ensures rv <==> objectInFlattenNaked(k,oo)
  ensures rv <==> objectInFlatten(k,oo)
  ensures rv <==> ( k in flatten(oo) )
{
  || (k in oo)
  || (exists o <- oo :: REALLY_FUCKING_IS_THERE(o.owner,k))
}



lemma FUCKING_REALLY_IS_THERE(oo : Owner, k : Object)
  decreases flatten(oo)
  requires AllReady(flatten(oo))
  requires k.Ready()

  requires k in flatten(oo)
  ensures objectInFlattenNaked(k,oo)
  ensures objectInFlatten(k,oo)
  ensures ( k in flatten(oo) )
{
  //  || (k in oo)
  //  || (exists o <- oo :: REALLY_FUCKING_IS_THERE(o.owner,k))
}



lemma  {:timeLimit 30} EXMORE(oo : Owner, k : Object, co : Owner, v : Object, m : Klon)
  //given objectInFlatten(b,oo), ensure  objectInFlatten(c,co)
  //we search upwards from oo & co to find b & c
  //we have some concrete set of owners oo and k is in oo

  //need to show c in co

  decreases flatten(oo)
  requires AllReady(flatten(oo))
  requires k.Ready()
  requires AllReady(flatten(co))
  requires v.Ready()
  requires klonCalid(m)
  requires m.m.Keys >= oo
  requires k in m.m.Keys

  //requires co == mapThruKlon(oo, m)
  //this only applies to inside & perhas outside
  //but NOT if we're at an the pivot!
  //so let's not do that then
  requires v  == m.m[k]   //the question is not whether c is the clone of b
  //or even whether m.m[b] exists to be found
  //the question is solely whether the ownership relationship
  //betweken co and c parallels that between oo and b

  requires k in flatten(oo)
  ensures objectInFlatten(k,oo)
  ensures (flatten(oo) >= k.AMFO)

  //ERR  ensures objectInFlatten(v,co)
  //ERR  ensures v in flatten(co)
  //ERR  ensures (flatten(co) >= v.AMFO)

{
  NotGivenLightly(k,oo);  //redundant but I'm not going to delete a call to "not given lightly
  BUNKY(k,oo); ///?
  assert klonLine(k,v,m);
  assert klonIdentity(k,v,m);

  //from klonIdentity
  if (k == m.o) {

    assert  && (v == m.m[k])
            && (k != v)
            && (v == m.c)
            && (v.owner == m.clowner)
            && (v.bound == m.clbound)
      ;

    assert v == m.m[k];
    // assert co == mapThruKlon(oo,m);  //  not clear that these make sense
    // assert v in co;                  //  cos well  assert co == v.owner;    // should **fail**

    ////////////////////////
    //  FUCKED ///  work out the shit shit shit what to do here     ///
    ////////////////////////
    assume objectInFlatten(v,co);
    ////////////////////////
    //  FUCKED ///  work out the shit shit shit what to do here     ///
    ////////////////////////

  } else if (outside(k, m.o))  { ///////////////////////////////////////////////////////////////////
    assert k != m.o;
    assert k == v;
    assert k.bound == v.bound;
    assert k.owner == v.owner;

    assert flatten(k.owner) == flatten(v.owner);

    assert objectInFlatten(k,oo);

  } else { //////////////////////////////////////////////////////////////////////////////
    assert strictlyInside(k, m.o) by {
      assert not(outside(k, m.o));
      assert not(not(inside(k,m.o)));
      assert inside(k,m.o);

      assert not(k == m.o);
      STRICTLY_COME_INSIDE(k,m.o);
      assert strictlyInside(k, m.o);
    }
    assert k != m.o;
    assert k != v;
    assert v.bound == mapThruKlon(k.bound, m);
    assert v.owner == mapThruKlon(k.owner, m);


    assert objectInFlatten(k,oo);

  } ////////////////////////////////////////////////////////////////////////////////////

  //////
  ////////
  ////////////
  ///////////////// MOVIN' ON UP

  assert objectInFlatten(k,oo);
  //ERR   assert objectInFlatten(v,co);
}



//{:timeLimit 30}
lemma AVIEMORE(oo : Owner, k : Object, co : Owner, v : Object, m : Klon)
  //given objectInFlatten(b,oo), ensure  objectInFlatten(c,co)
  //we search upwards from oo & co to find b & c
  decreases flatten(oo)
  requires AllReady(flatten(oo))
  requires k.Ready()
  requires AllReady(flatten(co))
  requires v.Ready()
  requires klonCalid(m)
  requires m.m.Keys >= oo
  requires k in m.m.Keys

  //requires co == mapThruKlon(oo, m)
  //this only applies to inside & perhas outside
  //but NOT if we're at an the pivot!
  //so let's not do that then
  requires v  == m.m[k]   //the question is not whether c is the clone of b
  //or even whether m.m[b] exists to be found
  //the question is solely whether the ownership relationship
  //betweken co and c parallels that between oo and b

  requires k in flatten(oo)

  //////////////////////////////////////////////
  requires k in oo
  //////////////////////////////////////////////

  ensures objectInFlatten(k,oo)
  ensures (flatten(oo) >= k.AMFO)

  //  ensures objectInFlatten(v,co)
  //  ensures v in flatten(co)
  //  ensures (flatten(co) >= v.AMFO)

{
  assert objectInFlatten(k,oo);
  assert (flatten(oo) >= k.AMFO);

  if (k == m.o) {

    assume objectInFlatten(v,co);

  } else if (outside(k, m.o)) {
    assert m.m[k] == k == v;
    assert k == v;
    assert k.owner == v.owner;
    assert k in oo;
    //ERR      assert v in co;
    //ERR      assert oo >= k.owner;
    //ERR      assert v.owner == mapThruKlon(k.owner, m);
    //ERR      assert co >= v.owner;
    //ERR      assert objectInFlatten(v,co);

  } else {
    //ERR    assert strictlyInside(k, m.o);   //MAKES NOFUCKING SENSE!
    assert k != m.o;
    assert (k != v);
    assert (v.bound == mapThruKlon(k.bound, m));
    assert (v.owner == mapThruKlon(k.owner, m));
    //ERR     assert co == mapThruKlon(oo, m);
    //ERR     assert objectInFlatten(v,co);
  }


  //ERR    assert objectInFlatten(v,co);
  //ERR    assert v in flatten(co);
  //ERR    assert (flatten(co) >= v.AMFO);
}













function OWNER_OF_CLONE(k : Object, m : Klon) : (rv : Owner)
  reads m.hns()
  requires k.Ready()
  requires klonCalid(m)
  requires m.ownersInKlon(k)
  requires m.objectInKlon(m.o)
  ensures m.objectInKlon(k) ==> (rv == m.m[k].owner)
{
  if (k == m.o) then (m.clowner)
  else if (outside(k, m.o))
  then (assert k != m.o;
        //assert k == m.m[k];
        k.owner)
  else (
      assert strictlyInside(k, m.o);
      mapThruKlon(k.owner, m))
}



lemma POINTWISE(aa : Owner, bb : Owner)
  requires forall o <- aa :: o.Ready()
  requires forall o <- bb :: o.Ready()
  ensures (aa >= bb) <==> (forall o <- bb :: o in aa)
{}

lemma FLATWISE(aa : Owner, bb : Owner)
  requires forall o <- aa :: o.Ready()
  requires forall b <- bb :: b.Ready()
  ensures (flatten(aa) >= flatten(bb))
     <==> (forall b <- flatten(bb) :: b in flatten(aa))

  ensures (flatten(aa) >= flatten(bb))
     <==> (forall b <- flatten(bb) :: exists a <- aa :: b in a.AMFO)

  ensures (flatten(aa) >= flatten(bb))
     <==> (forall b <- bb :: exists a <- aa :: a.AMFO >= b.AMFO)

  ensures (flatten(aa) >= flatten(bb))
     <==> (forall b <- bb :: exists a <- aa :: inside(a,b))

  ensures (flatten(aa) >= flatten(bb))
     <==> (forall b <- bb :: flatten(aa) >= b.AMFO)
{}





predicate flattenInFlatten(bb : Owner, aa : Owner) : (rv : bool)
  ensures rv <==> (flatten(aa) >= flatten(bb))
{
  assume forall b <- bb :: b.Ready();
  assume forall a <- aa :: a.Ready();

  forall b <- bb :: objectInFlatten(b, aa)
}

predicate objectIsATransitiveOwnerOf(b : Object, aa : Owner) : (rv : bool)
{ objectInFlatten(b, aa) }

predicate objectInFlatten(b : Object, aa : Owner) : (rv : bool)
  decreases flatten(aa)
  ensures rv <==> b in flatten(aa)
{
  assume                   b.Ready();
  assume forall a <- aa :: a.Ready();

  || (b in aa)
  || (exists a <- aa :: objectInFlatten(b,a.owner))
}

predicate objectInFlattenNaked(b : Object, aa : Owner) : (rv : bool)
  decreases flatten(aa)
{
  assume                   b.Ready();
  assume forall a <- aa :: a.Ready();

  || (b in aa)
  || (exists a <- aa :: objectInFlatten(b,a.owner))
}

lemma FUNKY(b : Object, a : Object)
  requires b.Ready()
  requires a.Ready()
  requires b in a.AMFO
  ensures a.AMFO >= b.AMFO
  ensures inside(a,b)
{}

lemma JUNKY(b : Object, aa : Owner)
  requires b.Ready()
  requires forall o <- aa :: o.Ready()
  ensures objectInFlatten(b,aa) <==> exists a <- aa :: inside(a,b)
  ensures objectInFlatten(b,aa) <==> exists a <- aa :: (a.AMFO >= b.AMFO)
  ensures objectInFlatten(b,aa) <==> (flatten(aa) >= b.AMFO)
  ensures objectInFlatten(b,aa) <==> (b in flatten(aa))

  ensures objectInFlatten(b,aa) <==> flattenInFlatten({b},aa)
{}


lemma MUNKY(b : Object, aa : Owner, cc : Owner)
  requires b.Ready()
  requires forall o <- aa :: o.Ready()
  requires forall o <- cc :: o.Ready()
  requires flatten(aa) >= flatten(cc)
  requires objectInFlatten(b,cc)
  ensures objectInFlatten(b,aa)
{}

lemma BUNKY(b : Object, aa : Owner)
  requires b.Ready()
  requires forall o <- aa :: o.Ready()
   ensures (flatten(aa) >= b.AMFO) <==> (b in flatten(aa))
   ensures objectInFlatten(b,aa) <==> (b in flatten(aa))
{}

lemma DUNKY(b : Object)
  requires b.Ready()
  ensures flatten(b.owner) == b.AMFX
{}

predicate objectInsideOwner0(o : Object, oo : Owner)
{
  assume o.Ready();
  assume forall ooo <- oo :: ooo.Ready();

  flatten(oo) <= o.AMFO
}

predicate objectInsideOwner1(o : Object, oo : Owner)
{
  assume o.Ready();
  assume forall x <- oo :: x.Ready();

  exists ooo <- oo :: inside(o,ooo)
}

predicate objectInsideOwner2(o : Object, oo : Owner)
{
  assume o.Ready();
  assume forall x <- oo :: x.Ready();

  exists ooo <- oo :: o in ooo.AMFO
}


// lemma LobjectInsideOwner(o : Object, oo : Owner)
//   ensures objectInsideOwner0(o,oo) == objectInsideOwner1(o,oo)
//   ensures objectInsideOwner0(o,oo)                             == objectInsideOwner2(o,oo)
//   ensures                             objectInsideOwner1(o,oo) == objectInsideOwner2(o,oo)
// {}



lemma  {:verify false} MULDOON007(soup : Owner, pivot : Object, m : Klon)
  //equational version of getting from forall o x(o) == x'(o)
  //to set o x(o) == set o x'(o)
  //have made some progress but not all the way -currently does not work 02Dec2026
  decreases allAMFOs(soup), 3
  requires forall o <- soup :: o.Ready()
  requires m.Calid()
  requires m.o == pivot
  requires m.allInKlon(soup)

  //  requires forall o <- soup ::
  //                (set ooo <- collectObjectOutsideAvoiding(o,m.o)      :: ooo) ==
  //                (set ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo)

  requires forall o <- soup ::
             collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)
{

///the magic lines?
  // assert forall oo <- soup :: (set ooo <- collectStrictlyInside({oo},pivot) :: ooo) == (set ooo <- collectStrictlyInside({oo},pivot) :: ooo);
  // assert (set oo <- soup, ooo <- (set x <- collectStrictlyInside({oo},pivot)) :: ooo) == (set oo <- soup, ooo <- collectStrictlyInside({oo},pivot) :: ooo);
  // assert (set oo <- soup, ooo <- collectStrictlyInside({oo},pivot) :: ooo) == (set oo <- soup, ooo <- collectStrictlyInside({oo},pivot) :: ooo);


  //actually works :-)  //doesnt mean much...
  assert forall o <- soup ::
      (set ooo <- collectObjectOutsideAvoiding(o,m.o)      :: ooo) ==
      (set ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);

  assert forall o <- soup ::
      (set ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo) <=
      collectObjectOutsideAvoiding(o,m.o);  //REAL MEN R TUFF
  assert forall o <- soup ::
      (set ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo) >=
      collectObjectOutsideAvoiding(o,m.o);  //REAL MEN R TUFF
  assert forall o <- soup ::
      (set ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo) ==
      collectObjectOutsideAvoiding(o,m.o);  //REAL MEN R TUFF

  assert (set o <- soup :: (set ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)) ==
         (set o <- soup :: (set ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo));
}

//  assert (set o <- soup, ooo <- (set x <- collectObjectOutsideAvoiding(o,m.o)) :: ooo) ==
//         (set o <- soup, ooo <- (set x <- collectObjectOutsideAvoiding(m.m[o],m.c)) :: ooo);
//
//           assert (set o <- soup, ooo <- (set x <- collectObjectOutsideAvoiding(o,m.o)) :: ooo) ==
//                  (set o <- soup,        ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo);
//
//           assert (set o <- soup, ooo <- (set x <- collectObjectOutsideAvoiding(m.m[o],m.c)) :: ooo) ==
//                  (set o <- soup,        ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);


//doesnt work
//  assert (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o)      :: ooo) <=
//         (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
//  assert (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o)      :: ooo) >=
//         (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
//  assert (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o)      :: ooo) ==
//         (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
//
//         assert (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo) ==
//                (set c <- mapThruKlon(soup,m), ooo <- collectObjectOutsideAvoiding(c,m.c) :: ooo);
//
//         assert (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo) ==
//                (set c <- mapThruKlon(soup,m), ooo <- collectObjectOutsideAvoiding(c,m.c) :: ooo);

// //FUCKRD--vvvvv
//           assume (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo) ==
//                  (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
// //FUCKRD--vvvvv
//           assume (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo) ==
//                  (set c <- mapThruKlon(soup,m), ooo <- collectObjectOutsideAvoiding(c,m.c) :: ooo);
//






lemma MULDOON008(soup : Owner, pivot : Object, m : Klon)
  //equational version of getting from forall o x(o) == x'(o)
  //to set o x(o) == set o x'(o)
  //have made some progress but not all the way - 02Dec2026
  decreases allAMFOs(soup), 3
  requires forall o <- soup :: o.Ready()
  requires m.Calid()
  requires m.o == pivot
  requires m.allInKlon(soup)

  requires forall o <- soup ::
             collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)

{
  //       var omo := (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo);
  //       var cmc := (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
  //
  //       assert omo == cmc;     //works down to here but not further on
  //       cant obviously export the result.

  forall  x <- (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo)
    ensures (x in  (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo))
  {
    assert exists e <- soup :: x in collectObjectOutsideAvoiding(e,m.o);
    var e :| e in soup && (x in collectObjectOutsideAvoiding(e,m.o));
    assert collectObjectOutsideAvoiding(e,m.o) == collectObjectOutsideAvoiding(m.m[e],m.c);
    assert x in collectObjectOutsideAvoiding(m.m[e],m.c);
    assert x in (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
  }

  //wont verify because usual crap reasons
  // assert forall  x <- (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo)
  //    ::  (x in  (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo));
}

// forall  x <- (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo)
//    ensures (x in  (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo))
//      {
//        assert exists e <- soup :: x in collectObjectOutsideAvoiding(e,m.o);
//        var e :| e in soup && (x in collectObjectOutsideAvoiding(e,m.o));
//        assert collectObjectOutsideAvoiding(e,m.o) == collectObjectOutsideAvoiding(m.m[e],m.c);
//        assert x in collectObjectOutsideAvoiding(m.m[e],m.c);
//        assert x in (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
//      }

//       assert forall x <- (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo) ::
//               x in  (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
//
//       assert forall x <- (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo) ::
//               x in  (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo);
//
//       assert (set o <- soup, ooo <-  coll/lectObjectOutsideAvoiding(o,m.o) :: ooo) ==
//              (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);


///dafny idea = deafine Lone(or whaver) as a set wtih 0,,1 members :-)  val gets the value out??


lemma MULDOON009(soup : Owner, pivot : Object, omo : Owner, cmc : Owner, m : Klon)
  //equational version of getting from forall o x(o) == x'(o)
  //to set o x(o) == set o x'(o)
  //have made some progress but not all the way - 02Dec2026
  decreases allAMFOs(soup), 2
  requires forall o <- soup :: o.Ready()
  requires m.Calid()
  requires m.o == pivot
  requires m.allInKlon(soup)

  requires forall o <- soup ::
             collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)

  requires omo == (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo)
  requires cmc == (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo)

  ensures omo == cmc

{
  assert omo == (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo);
  assert cmc == (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);

  assert omo == cmc;

  assert omo == collectOutsideAvoiding(soup,m.o);
  assert cmc == collectOutsideAvoiding(mtk(soup,m),m.c);
}




lemma MULDOON002(a : Owner, b : Object, m : Klon)
  requires a <= m.m.Keys
  requires b in m.m.Keys
  ensures mapThruKlon(a,m)+{m.m[b]} == mapThruKlon(a+{b},m)
{}


lemma MULDOON003(a : Owner, b : Owner, m : Klon)
  requires a <= m.m.Keys
  requires b <= m.m.Keys
  ensures mapThruKlon(a,m)+mapThruKlon(b,m) == mapThruKlon(a+b,m)
{}



lemma MULDOON004(soup : Owner, s : Object, pivot : Object)
  //equational version of getting from forall o x(o) == x'(o)
  //to set o x(o) == set o x'(o)
  //have made some progress but not all the way - 02Dec2026
  decreases allAMFOs(soup), 2
  requires forall o <- soup :: o.Ready()
  requires s.Ready()
  requires s !in soup

  ensures collectOutsideAvoiding(soup+{s},pivot) == collectOutsideAvoiding(soup,pivot) + collectObjectOutsideAvoiding(s,pivot)
{}




lemma MULDOON005(soup : Owner, s : Object, m : Klon)
  //equational version of getting from forall o x(o) == x'(o)
  //to set o x(o) == set o x'(o)
  //have made some progress but not all the way - 02Dec2026
  decreases allAMFOs(soup), 2, 5
  requires forall o <- soup :: o.Ready()
  requires s.Ready()
  requires s !in soup
  requires m.Calid()
  requires m.allInKlon(soup)
  requires soup <= m.m.Keys
  requires m.objectInKlon(s)

  requires forall o <- soup ::
             collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)
  requires collectObjectOutsideAvoiding(s,m.o) == collectObjectOutsideAvoiding(m.m[s],m.c)
  requires collectOutsideAvoiding(soup,m.o)    == collectOutsideAvoiding(mtk(soup,m),m.c)

  ensures  collectOutsideAvoiding(soup+{s},m.o) == collectOutsideAvoiding(mtk(soup+{s},m),m.c)
{
  MULDOON004(soup,        s,      m.o);
  assert collectOutsideAvoiding(soup+{s},m.o) == collectOutsideAvoiding(soup,m.o) + collectObjectOutsideAvoiding(s,m.o);

  MULDOON004(mtk(soup,m), m.m[s], m.c);
  MULDOON002(soup,s,m);
  assert mtk(soup+{s},m) == mtk(soup,m) + {m.m[s]};
  assert collectOutsideAvoiding(mtk(soup+{s},m),m.c) == collectOutsideAvoiding(mtk(soup,m),m.c) + collectObjectOutsideAvoiding(m.m[s],m.c);
}

lemma {:verify false} MULDOON006(soup : Owner, pivot : Object, m : Klon)
  //equational version of getting from forall o x(o) == x'(o)
  //to set o x(o) == set o x'(o)
  //have made some progress but not all the way - 02Dec2026
  //this doesn't work..≥
  decreases allAMFOs(soup), 2, 10
  requires forall o <- soup :: o.Ready()
  requires m.Calid()
  requires m.o == pivot
  requires m.allInKlon(soup)
  requires soup <= m.m.Keys

  requires forall o <- soup ::
             collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)
{
  var s := soup;
  var t : Owner := {};
  var c : Owner := {};
  assert s + t == soup;
  assert s !! t;
  while s != {}
    decreases s
    invariant t <= soup
    invariant s <= soup
    invariant forall o <- t :: o.Ready()
    // invariant c == collectOutsideAvoiding(t,m.o)
    // invariant c == collectOutsideAvoiding(mtk(t,m),m.c)
    invariant s +  t == soup
    invariant s !! t
    invariant forall u <- t :: u.Ready()
  {
    var old_s := s;
    var old_t := t;
    var old_c := c;
    var y : Object;
    y :| y in s;
    assert  collectObjectOutsideAvoiding(y,m.o) == collectObjectOutsideAvoiding(m.m[y],m.c);
    assert s + t == soup;
    assert y in s; assert y !in t;
    s := s - {y};
    //assert (s + t) == (soup - {y});
    //assert s + t == soup;
    assert old_s decreases to s;
    c := c + collectObjectOutsideAvoiding(y,m.o);
    MULDOON004(t,y,m.o);
    MULDOON004(mtk(t,m),m.m[y],m.c);

    assert y !in t;
    MULDOON005(t,y,m);
    t := t + {y};
  }
}


lemma  {:verify false} MULDOON001(soup : Owner, m : Klon)
  //recursive version of getting from forall o x(o) == x'(o)
  //to set o x(o) == set o x'(o)
  //decreases soup  (betterx` for recursion)
  decreases allAMFOs(soup), 2, 10
  requires forall o <- soup :: o.Ready()
  requires m.Calid()
  requires m.allInKlon(soup)
  requires soup <= m.m.Keys

  requires forall o <- soup ::
             collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)
  ensures (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
          ==
          (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo)
{
  if (soup == {}) {
    assert (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
           ==
           (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
    return; }

  assert soup > {};
  var o :| (o in soup);
  assert collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c);
  assert o in soup;
  var sone := soup - {o};
  assert sone < soup;
  assert allAMFOs(sone) == allAMFOs(soup) - o.AMFO;
  assert  allAMFOs(soup) >  allAMFOs(sone);
  assert allAMFOs(soup) decreases to allAMFOs(sone);
  MULDOON001(sone, m);

  assert  (set o <- sone, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
          ==
          (set o <- sone, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);

  assert soup == sone + {o};

  assert  (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
          ==
          (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
}


lemma {:verify false} OneGreenBottle(o : Object, oo : Owner)
  requires o.Ready()
  requires forall ooo <- oo :: ooo.Ready()
  requires o in oo
  ensures oo > (oo - {o})
  ensures oo decreases to (oo - {o})
  ensures allAMFOs(oo) > allAMFOs(oo - {o})
  ensures allAMFOs(oo) decreases to allAMFOs(oo - {o})
{
  assert o  in allAMFOs(oo);
  assert o  in allAMFOs(oo - {o});
}




lemma SetPlusMinus1<T>(whole : set<T>, most : set<T>, extra : T)
  // whole == most + exxtra
  requires extra in whole
  requires whole - {extra} == most
  ensures most + {extra} == whole
  ensures forall x :: ((x in whole) && (x !in most)) ==> (x == extra)
{}





lemma {:verify false} XXXMULDOON999(soup : Owner, m : Klon, closure : (Object,Object) -> Owner)
  //recursive version of getting from forall o x(o) == x'(o)
  //to set o x(o) == set o x'(o)
  //decreases soup  (betterx` for recursion)
  decreases soup
  requires forall o <- soup :: o.Ready()
  requires m.Calid()
  requires m.allInKlon(soup)
  requires soup <= m.m.Keys

  requires forall o <- soup ::
             closure(o,m.o) == closure(m.m[o],m.c)
  ensures (set o <- soup, ooo <- closure(o,m.o) :: ooo)
          ==
          (set o <- soup, ooo <- closure(m.m[o],m.c) :: ooo)
{
  if (soup == {}) {
    assert (set o <- soup, ooo <- closure(o,m.o) :: ooo)
           ==
           (set o <- soup, ooo <- closure(m.m[o],m.c) :: ooo);
    return; }

  assert soup > {};
  //  var o :| (o in soup) && (allAMFOs(soup) decreases to allAMFOs((soup - {o})));
  var o :| (o in soup);
  assert closure(o,m.o) == closure(m.m[o],m.c);

  var sone := soup - {o};

  SetPlusMinus1(soup,sone,o);
  assert forall x :: ((x in soup) && (x !in sone)) ==> (x == o);

  assert o in soup;
  assert o !in sone;

  assert (soup decreases to (soup - {o}));

  assert  (set x <- sone, ooo <- closure(x,m.o) :: ooo)
          ==
          (set x <- sone, ooo <- closure(m.m[x],m.c) :: ooo)
  by { XXXMULDOON999(sone, m, closure); }

  //
  //   assert  (set x <- sone + {o}, ooo <- closure(x,m.o) :: ooo)
  //             ==
  //             (set x <- sone + {o}, ooo <- closure(m.m[x],m.c) :: ooo);

  assert soup == sone + {o};


  forall x <- soup ensures ((set x <- soup, ooo <- closure(x,m.o) :: ooo)
                            ==
                            (set x <- soup, ooo <- closure(m.m[x],m.c) :: ooo))
  {
    if (x in sone)
    {
      assert closure(x,m.o) == closure(m.m[x],m.c);
    } else {
      assert (x !in sone) && (x in soup);
      assert closure(o,m.o) == closure(m.m[o],m.c);
      assert forall x :: ((x in soup) && (x !in sone)) ==> (x == o);
      assert x == o;
    }
    assert closure(x,m.o) == closure(m.m[x],m.c);
  }


  assert  (set x <- soup, ooo <- closure(x,m.o) :: ooo)
          ==
          (set x <- soup, ooo <- closure(m.m[x],m.c) :: ooo);
}



lemma XXXMULDOON888(soup : Owner, m : Klon)
  //recursive version of getting from forall o x(o) == x'(o)
  //to set o x(o) == set o x'(o)
  //decreases soup  (betterx` for recursion)
  decreases soup
  requires forall o <- soup :: o.Ready()
  requires m.Calid()
  requires m.allInKlon(soup)
  requires soup <= m.m.Keys

  requires forall o <- soup ::
             collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)
  ensures (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
          ==
          (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo)
{

  assert forall o <- soup :: collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c);
  var xfun : (Object,Object) -> Owner := collectObjectOutsideAvoiding;
  assert forall o <- soup :: xfun(o,m.o) == xfun(m.m[o],m.c);


  XXXMULDOON999(soup,m,collectObjectOutsideAvoiding)  by
  {
    assert forall o <- soup :: collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c);

  }
}
