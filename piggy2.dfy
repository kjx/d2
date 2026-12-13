include "Ownership.dfy"
include "Bound.dfy"
include "Ownership-Flatten.dfy"
include "Set-Lemmata.dfy"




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

  requires flatten(oo) >= flatten(ob)

  ensures flattenInFlatten(ob,oo)

  ensures flattenInFlatten(cb,co)
  ensures flatten(co) >= flatten(cb)

////////////////////////
//  FUCKED ///       ///
////////////////////////
  requires m.o !in flatten(oo)
////////////////////////
//  FUCKED ///       ///
////////////////////////
{
  assert flatten(oo) >= flatten(ob);

  forall b <- ob ensures (objectInFlatten(b,oo) && objectInFlatten(m.m[b],co))
    {
      assert objectInFlatten(b,oo);
      assert co == mapThruKlon(oo, m);
      var c := m.m[b];

      BENMORE(oo,b,co,c,m);
      assert objectInFlatten(m.m[b],co);
    }

  assert flattenInFlatten(cb,co);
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




lemma   BENMORE(oo : Owner, b : Object, co : Owner, c : Object, m : Klon)
  //given objectInFlatten(b,oo), ensure  objectInFlatten(c,co)
  //we search upwards from oo & co to find b & c
 decreases flatten(oo)
  requires AllReady(flatten(oo))
  requires b.Ready()
  requires AllReady(flatten(co))
  requires c.Ready()
  requires klonCalid(m)
  requires m.m.Keys >= oo
  requires b in m.m.Keys

  requires co == mapThruKlon(oo, m)
        //this only applies to inside & perhas outside
        //but NOT if we're at an the pivot!
  requires c  == m.m[b]   //the question is not whether c is the clone of b
                          //or even whether m.m[b] exists to be found
                          //the question is solely whether the ownerhsip relationsship
                          //between co and c parallels that between oo and b

  requires b in flatten(oo)
   ensures objectInFlatten(b,oo)

   ensures objectInFlatten(c,co)
   ensures c in flatten(co)

{
   NotGivenLightly(b,oo);  //redundant but I'm not going to delete a call to "not given lightly"



  assert co == mapThruKlon(oo,m);

   if (b in oo) {
    assert co == mapThruKlon(oo,m);
      assert c == m.m[b];


      assert  objectInFlatten(b,oo);
      assert  objectInFlatten(c,co);
      return;
    }

//at this point we haven't found b in oo (nor c in co)
//we expect b is in oo and are trying to show that for c in co

//===> do we need to check all owners or can we pick just one????



  assert (exists k : Object <- oo :: objectInFlatten(b,k.owner));





  var k :| (k in oo) && objectInFlatten(b,k.owner);

  assert k.Ready();
  assert flatten(oo) >= flatten(k.owner);
  assert flatten(oo) decreases to flatten(k.owner);

  var v := m.m[k];
  assert klonLine(k,v,m);
  assert klonIdentity(k,v,m);

  JUNKY(b,k.owner);
  //  JUNKY(c,v.owner);
  assert objectInFlatten(b,k.owner);
  assert exists o <- k.owner :: inside(o,b);
//  assert exists o <- v.owner :: inside(o,c);

  //from klonIdentity
  if (k == m.o) { //////////////////////////////////////////////////////////////////////////////

      ////////////////////////
      //  FUCKED ///       ///
      ////////////////////////
        assert m.o in flatten(oo);  ///whAT THE FUCK
      ////////////////////////
      //  FUCKED ///       ///
      ////////////////////////

      assert  && (k != v)
              && (v == m.c)
              && (v.owner == m.clowner)
              && (v.bound == m.clbound)
              ;

assert k in oo;
assert v == m.m[k];
// assert co == mapThruKlon(oo,m);  //  not clear that these make sense
// assert v in co;                  //  cos well  assert co == v.owner;    // should **fail**

      ////////////////////////
      //  FUCKED ///  work out the shit shit shit what to do here     ///
      ////////////////////////
      assert objectInFlatten(k,oo);
      assert objectInFlatten(v,co);
      ////////////////////////
      //  FUCKED ///  work out the shit shit shit what to do here     ///
      ////////////////////////


          BENMORE(k.owner, b, v.owner, c, m);

MUNKY(b,oo,k.owner);
MUNKY(c,co,v.owner);

      assert  objectInFlatten(b,oo);
      assert  objectInFlatten(c,co);

  } else if (outside(k, m.o))  { ///////////////////////////////////////////////////////////////////
                          assert k != m.o;
                          assert k == v;
                          assert k.owner == v.owner;

                          assert forall oo <- k.owner ::
                                  && (oo in v.owner)
                                  && (oo == m.m[oo])
                                  && (mapThruKlon(k.owner,m) == k.owner == v.owner)
                                  ;

   assert objectInFlatten(k,oo);
   assert objectInFlatten(v,co);
MUNKY(b,oo,k.owner);
MUNKY(c,co,v.owner);
      assert objectInFlatten(b,k.owner);
      assert objectInFlatten(c,v.owner);

   /// BENMORE(k.owner, b, v.owner, c, m);   // at this point we know k==v, so k.owner==v,owner, etc

      assert exists o <- co :: inside(o,v);

   //assert c in flatten(co); //can we et this here? or onlyt afrer recursion?

          BENMORE(k.owner, b, v.owner, c, m);

MUNKY(b,oo,k.owner);
MUNKY(c,co,v.owner);

      assert  objectInFlatten(b,oo);
      assert  objectInFlatten(c,co);

   } else { //////////////////////////////////////////////////////////////////////////////
          assert strictlyInside(k, m.o);
          assert k != m.o;
          assert (k != v);
          assert (v.bound == mapThruKlon(k.bound, m));
          assert (v.owner == mapThruKlon(k.owner, m));


assert flatten(oo) >= flatten(k.owner);
assert flatten(oo) decreases to flatten(k.owner);

          BENMORE(k.owner, b, v.owner, c, m);

MUNKY(b,oo,k.owner);
MUNKY(c,co,v.owner);

      assert  objectInFlatten(b,oo);
      assert  objectInFlatten(c,co);

   } ////////////////////////////////////////////////////////////////////////////////////




  assert  objectInFlatten(b,k.owner);
//  assert  objectInFlatten(c,v.owner);


  assert objectInFlatten(b,oo);
//xx    assert objectInFlatten(c,co);
//xx  assert c in flatten(co);
}

lemma POINTWISE(aa : Owner, bb : Owner)
  requires forall o <- aa :: o.Ready()
  requires forall o <- bb :: o.Ready()
  ensures (aa >= bb) <==> (forall o <- bb :: o in aa)
{}

lemma FLATWISE(aa : Owner, bb : Owner)
  requires forall o <- aa :: o.Ready()
  requires forall o <- bb :: o.Ready()
  ensures (flatten(aa) >= flatten(bb))
     <==> (forall o <- flatten(bb) :: o in flatten(aa))

  ensures (flatten(aa) >= flatten(bb))
     <==> (forall o <- flatten(bb) :: exists z <- aa :: o in z.AMFO)

  ensures (flatten(aa) >= flatten(bb))
     <==> (forall o <- bb :: exists z <- aa :: z.AMFO >= o.AMFO)
{}

predicate flattenInFlatten(bb : Owner, aa : Owner) : (rv : bool)
   ensures rv <==> (flatten(aa) >= flatten(bb))
   {
     assume forall b <- bb :: b.Ready();
     assume forall a <- aa :: a.Ready();

     forall b <- bb :: objectInFlatten(b, aa)
   }

predicate objectInFlatten(b : Object, aa : Owner) : (rv : bool)
 decreases flatten(aa)
   ensures rv <==> b in flatten(aa)
 {
     assume                   b.Ready();
     assume forall a <- aa :: a.Ready();

     || (b in aa)
     || (exists a <- aa :: objectInFlatten(b,a.owner))
 }

lemma FUNKY(aa : Object, bb : Object)
  requires aa.Ready()
  requires bb.Ready()
  requires aa in bb.AMFO
   ensures bb.AMFO >= aa.AMFO
{}

lemma JUNKY(b : Object, aa : Owner)
  requires b.Ready()
  requires forall o <- aa :: o.Ready()
   ensures objectInFlatten(b,aa) <==> exists a <- aa :: inside(a,b)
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


// wotif o.AMFO == o, aa, bb;   aa.AMFO = aa;  bb.AMFO == bb.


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
