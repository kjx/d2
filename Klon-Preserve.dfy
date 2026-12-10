//include "Ownership.dfy"
include "Ownership-Collect.dfy"


//this all depends on Klon, soi shohjld be renamed into Klon
// the stuff that depenmds on the Klon are doing the "vertical" mapping
// between original and clojne

//main mapping methods
//sp;lit thru klonm
//support lemmers




//{:timeLimit 30}
lemma CLONING_PRESERVES_OWNERSHIP(oo : Owner, ob : Bound, co : Owner, cb : Bound, m : Klon)
 //is this name OVERKILL???
 //should it also do bounds?  --- currentlyt NO!
  requires AllReady(flatten(oo))
  requires AllReady(flatten(ob))
  requires AllReady(flatten(co))
  requires AllReady(flatten(cb))
  requires klonCalid(m)
  requires m.m.Keys >= oo
  requires m.m.Keys >= ob

  requires co == mapThruKlon(oo, m)
  requires cb == mapThruKlon(ob, m)

//split01 precomnditions
   requires owner_split01(oo,ob,m)
   requires trollsBetterMindTheirOwnfFuckingBusiness(oo,ob,m.o)
//
//thee below subsumed by preconditions split01. i.e. the two requirements above
//  requires flatten(oo) >= flatten(ob)
//  requires stupidlyHappy(oo,ob,m.o) //GRRRRR do we ereally want / need this?   GRRRRRR
 // requires boundsOK(oo,ob) ////HMM do we *always* need this? or not?
 //problem with keeping boundsOK here is that it means we can' use this to prove boundsOK  properlylater...
  //                          ////I'm not sure we do, e.g. the below :-)
  //                          ///our shoudl we unify this with stupidlyHappy??


   ensures flatten(co) >= flatten(cb)
  //  ensures stupidlyHappy(oo,ob,m.o) ==> stupidlyHappy(co,cb,m.c)
  //  ensures boundsOK(oo,ob) ==> boundsOK(co,cb)
{
//  assert (forall o <- oo :: flatten(o.ownerBound()) >= flatten(ob));
      assert m.o.Ready();      assert m.c.Ready();

     var ooSP := flownerSplit(oo, m.o);
  // UNPACK_flownerSplitOK(oo,m.o,ooSP);

     var coSP := flownerSplit(co, m.c);
  // UNPACK_flownerSplitOK(co,m.c,coSP);

     var obSP := flownerSplit(ob, m.o);
  // UNPACK_flownerSplitOK(ob,m.o,obSP);

     var cbSP := flownerSplit(cb, m.c);
  // UNPACK_flownerSplitOK(cb, m.c, cbSP);

SPLIT01MONOTONIC(ooSP,obSP);   ///does a lot of work, this one

  // flownerAll_MONOTONIC(oo,ob,m.o);
  // flownerAll_SONOMONIC_AND_HAPPY_AND_BOUNDS(oo,ooSP,ob,obSP,m.o);

//  //  //  //  //  //  //  //  //  //  //  //  //  //  //
MAPPING_INSIDE(oo,ooSP,co,coSP,m);

   assert klonCalid(m);
   assert oo <= m.m.Keys;
   assert co == mapThruKlon(oo,m);
   assert flownerSplitOK(ob, m.o,obSP);
   assert flownerSplitOK(cb, m.c,cbSP);

MAPPING_INSIDE(ob,obSP,cb,cbSP,m);



  assert ooSP.fSin >= obSP.fSin;
  M4K(ooSP.fSin, obSP.fSin, coSP.fSin, cbSP.fSin, m);
  assert coSP.fSin >= cbSP.fSin;

// ////////////////////////////////////////////////////////////
// //outside

MAPPING_OUTSIDE(oo,ooSP,co,coSP,m);
MAPPING_OUTSIDE(ob,obSP,cb,cbSP,m);
//

//////////////////////////////////////////////////////////
// the pivot
  //
  // MAP_THRU_KLON(oo,co,m);
  // MAP_THRU_KLON(ob,cb,m);
  //

  UNPACK_flownerSplitOK(oo,m.o,ooSP);
  UNPACK_flownerSplitOK(ob,m.o,obSP);
  UNPACK_flownerSplitOK(co,m.c,coSP);
  UNPACK_flownerSplitOK(cb,m.c,cbSP);

     MAPPING_PIVOT(oo,ooSP,co,coSP,m);    ///  look  ///
     MAPPING_PIVOT(ob,obSP,cb,cbSP,m);   ///  here  ///



  assert ooSP.fPvt >= obSP.fPvt;
  assert ooSP.pivot == obSP.pivot;
  assert coSP.pivot == cbSP.pivot;
  assert m.m.Keys >= ooSP.soup;
  assert m.m.Keys >= obSP.soup;
  assert coSP.soup == mapThruKlon(ooSP.soup, m);
  assert cbSP.soup == mapThruKlon(obSP.soup, m);
  assert split01(ooSP,obSP);
  assert (ooSP.fPvt == {})  <==> (coSP.fPvt == {});
  assert (ooSP.fPvt == ooSP.pivot.AMFO) <==> (coSP.fPvt == coSP.pivot.AMFO);



     MAPPING_PIVOT_FOUR(ooSP,obSP,coSP,cbSP,m);

     DOUBLE_SPLIT_OnlyPivot(oo, co, ooSP, coSP, m);
//STUPIDLY_HAPPY_To_OnlyPivot(oo,ob,ooSP,obSP,m.o);
     DOUBLE_SPLIT_OnlyPivot(ob, cb, obSP, cbSP, m);

   assert (ooSP.pivot  in ooSP.fAll) ==> (ooSP.fPvt == ooSP.pivot.AMFO);
   assert (ooSP.pivot !in ooSP.fAll) ==> (ooSP.fPvt == {});
   assert (ooSP.pivot  in ooSP.fAll) ==> (coSP.pivot in coSP.fAll);
   assert (coSP.pivot  in coSP.fAll) ==> (coSP.fPvt == coSP.pivot.AMFO);
   assert (coSP.pivot !in coSP.fAll) ==> (coSP.fPvt == {});

  assert AllReady(flatten(co)) && AllReady(flatten(cb));

ONLY_PIVOT(oo,m.o,ooSP.fPvt);
ONLY_PIVOT(ob,m.o,obSP.fPvt);
ONLY_PIVOT(co,m.c,coSP.fPvt);
ONLY_PIVOT(cb,m.c,cbSP.fPvt);

// / / / / / / / / / / / / / / / / / / / / / / / / / / / / / / / /




  assert coSP.fSin >= cbSP.fSin;
  assert coSP.fOut >= cbSP.fOut;
  assert coSP.fPvt >= cbSP.fPvt;
  assert coSP.fOut+coSP.fPvt >= cbSP.fOut+cbSP.fPvt;

  assert collectStrictlyInside(co,m.c) >= collectStrictlyInside(cb,m.c);

  assert (collectBeyondPivot(co,m.c) + collectOutsideAvoiding(co,m.c)) >= (collectBeyondPivot(cb,m.c) + collectOutsideAvoiding(cb,m.c));


FLOWER_JOIN_All(co,cb,m.c);

assert coSP.fAll >= cbSP.fAll;
assert flatten(co) >= flatten(cb);
// assert (forall o <- co :: flatten(o.ownerBound()) >= flatten(cb));
// assert boundsOK(co,cb);
// assert (forall r <- cb | outside(r,m.c) :: exists s <- co :: outside(s,m.c) && inside(s,r));
//
// assert stupidlyHappy(co,cb, m.o);
// flownerAll_SONOMONIC_AND_HAPPY_AND_BOUNDS(co,coSP,cb,cbSP,m.c);


}






//{:timeLimit 30}
lemma CLONING_PRESERVES_BOUNDS(oo : Owner, ob : Bound, co : Owner, cb : Bound, m : Klon)
  requires AllReady(flatten(oo))
  requires AllReady(flatten(ob))
  requires AllReady(flatten(co))
  requires AllReady(flatten(cb))
  requires klonCalid(m)
  requires m.m.Keys >= oo
  requires m.m.Keys >= ob

  requires co == mapThruKlon(oo, m)
  requires cb == mapThruKlon(ob, m)

//split01 precomnditions
   requires owner_split01(oo,ob,m)
   requires trollsBetterMindTheirOwnfFuckingBusiness(oo,ob,m.o)
//

  requires flatten(oo) >= flatten(ob)
  requires stupidlyHappy(oo,ob,m.o)
  requires boundsOK(oo,ob)

   ensures flatten(co) >= flatten(cb)
   ensures boundsOK(oo,ob)
  //  ensures stupidlyHappy(co,cb,m.c)
{
   CLONING_PRESERVES_OWNERSHIP(oo,ob,co,cb,m);

        assert (forall o <- oo :: flatten(o.ownerBound()) >= flatten(ob));

forall o <- oo ensures (flatten(m.m[o].ownerBound()) >= flatten(cb)) //by
   {
    assert trollsBetterMindTheirOwnfFuckingBusiness(o.ownerBound(),ob,m.o);
  assert m.objectInKlon(o);
//  assert strictlyInside(o,m.o); ///HHMMMMM
  assert flatten(o.ownerBound()) >= flatten(ob);



    CLONING_PRESERVES_OWNERBOUND(o, ob, m.m[o], cb, m);
   }

        assert (forall c <- co :: flatten(c.ownerBound()) >= flatten(cb));
   assert boundsOK(co,cb);
  //  assert stupidlyHappy(co,cb,m.c);

}


lemma CLONING_PRESERVES_OWNERBOUND(o : Object, ob : Owner, c : Object, cb : Owner, m : Klon)
// o is an owner of an underlyign object (likely yet to be created0)
// ob is the declared bound of that forthcoming object
  requires AllReady(flatten(ob))
  requires AllReady(flatten(cb))
  requires klonCalid(m)
  requires m.objectInKlon(o)
  requires m.m.Keys >= ob

  requires c == m.m[o]
  requires cb == mapThruKlon(ob, m)
///  requires strictlyInside(o,m.o)  ///HHMMMMM
  requires flatten(o.ownerBound()) >= flatten(ob)
  requires trollsBetterMindTheirOwnfFuckingBusiness(o.ownerBound(),ob,m.o)

   ensures flatten(c.ownerBound()) >= flatten(cb)
{
assume  flatten(o.ownerBound()) <= m.m.Keys;
assume  flatten(ob) <= m.m.Keys;
assume  boundsOK(o.ownerBound(),ob);

MAPPEN_ONE(o,m);



assume c.ownerBound() == mapThruKlon(o.ownerBound(),m);

CLONING_PRESERVES_OWNERSHIP(o.ownerBound(),ob, c.ownerBound(),cb , m);

       assert flatten(c.ownerBound()) >= flatten(cb);
}


lemma OWNER_BOUND_BOUND(o : Object)
 requires o.Ready()
  ensures AllReady( o.ownerBound() )
  ensures (o.owner == o.bound) ==> (o.ownerBound() == {o})
  ensures (o.owner != o.bound) ==> (o.ownerBound() == o.bound)
{}

























lemma MAPPING_INSIDE(os : Owner, os_sp : FlownerSplit, cs : Owner, cs_sp : FlownerSplit, m : Klon)
  //  requires AllReady(os_sp.fAll)
  //  requires AllReady(cs_sp.fAll)
  //  requires AllReady(mapThruKlon(os,m))
   requires klonCalid(m)
   requires os <= m.m.Keys
   requires cs == mapThruKlon(os,m)
   requires flownerSplitOK(os, m.o,os_sp)
   requires flownerSplitOK(cs, m.c,cs_sp)

    ensures mapThruKlon(os_sp.fSin, m) == cs_sp.fSin

{
  assume AllReady(os_sp.fAll);
  assume AllReady(cs_sp.fAll);
  assume AllReady(mapThruKlon(os,m));

  assert collectStrictlyInside(os,m.o) <= m.m.Keys;

  assert os_sp.fSin == collectStrictlyInside(os_sp.soup,m.o);
  assert cs_sp.fSin == collectStrictlyInside(cs_sp.soup,m.c);

  assert os_sp.fSin == collectStrictlyInside(os,m.o);
  assert cs_sp.fSin == collectStrictlyInside(mapThruKlon(os,m),m.c);

FLOWNER_ALL_COLLECT_StrictlyInside(os_sp.soup,m.o);
assert collectStrictlyInside(os_sp.soup,m.o) == collectStrictlyInside(os_sp.soup,m.o) == os_sp.fSin;
FLOWNER_ALL_COLLECT_StrictlyInside(cs_sp.soup,m.c);
assert collectStrictlyInside(cs_sp.soup,m.c) == collectStrictlyInside(cs_sp.soup,m.c) == cs_sp.fSin;

MASTERY_THRU(os_sp.soup,m);

 assert mapThruKlon(collectStrictlyInside(os,m.o),m) == collectStrictlyInside(mapThruKlon(os,m),m.c);
 assert mapThruKlon(os_sp.fSin, m) == mapThruKlon(collectStrictlyInside(os,m.o),m);
 assert cs_sp.fSin == collectStrictlyInside(mapThruKlon(os,m),m.c);
 assert mapThruKlon(os_sp.fSin, m) == cs_sp.fSin;

 }


//{:timeLimit 40}
lemma MAPPING_PIVOT(os : Owner, os_sp : FlownerSplit, cs : Owner, cs_sp : FlownerSplit, m : Klon)
   //verified 25Nov2026
   requires AllReady(flatten(os))
   requires AllReady(flatten(cs))
   requires m.o.Ready()
   requires m.c.Ready()
   requires klonCalid(m)
   requires flatten(os) <= m.m.Keys
   requires flownerSplitOK(os, m.o,os_sp)
   requires flownerSplitOK(cs, m.c,cs_sp)

   requires os <= m.m.Keys
   requires cs == mapThruKlon(os,m)

   requires os_sp.fPvt == collectBeyondPivot(os,m.o)
   requires cs_sp.fPvt == collectBeyondPivot(cs,m.c)

    ensures forall o <- os_sp.fPvt  :: klonLine(o,m.m[o],m)
    ensures forall o <- os_sp.fPvt  :: klonGeometry(o,m.m[o],m)
    ensures forall o <- os_sp.fPvt  :: klonIdentity(o,m.m[o],m)

    ensures flatten(os) == os_sp.fAll
    ensures flatten(cs) == cs_sp.fAll

    ensures if (m.o in os_sp.fAll)
              then ((os_sp.fPvt == m.o.AMFO) && (cs_sp.fPvt == m.c.AMFO))
              else ((os_sp.fPvt == {})       && (cs_sp.fPvt == {}))

    ensures (os_sp.fPvt == {})  <==> (cs_sp.fPvt == {})
    ensures (os_sp.fPvt == os_sp.pivot.AMFO) <==> (cs_sp.fPvt == cs_sp.pivot.AMFO)
    // ensures woodCrap(m.o,m.c,m)
{
    assert cs_sp == splitThruKlon(os_sp,m);
    MAP_THRU_KLON(os,cs,m);
    DOUBLE_SPLIT_OnlyPivot(os,cs,os_sp,cs_sp,m);
    // assert (m.o in flatten(os)) <==> (m.c in flatten(cs));
    // assert (m.o in os_sp.fAll)  <==> (m.c in cs_sp.fAll);

    UNPACK_flownerSplitOK(mapThruKlon(os,m),m.c,cs_sp);

    ONLY_PIVOT(os,m.o,os_sp.fPvt);
    ONLY_PIVOT(cs,m.c,cs_sp.fPvt);
    flownerOnly_collectBeyond_RESULT(os,os_sp.pivot,os_sp.fPvt);
    flownerOnly_collectBeyond_RESULT(cs,cs_sp.pivot,cs_sp.fPvt);

    LEMMA_collectBeyondPivot1(os,os_sp.pivot,os_sp.fPvt);
    LEMMA_collectBeyondPivot1(cs,cs_sp.pivot,cs_sp.fPvt);

    if (m.o in os_sp.fAll)
        {
          assert m.c in cs_sp.fAll;
          assert((os_sp.fPvt == m.o.AMFO) && (cs_sp.fPvt == m.c.AMFO));
          assert (os_sp.fPvt == {})  <==> (cs_sp.fPvt == {});
          assert (os_sp.fPvt == m.o.AMFO) <==> (cs_sp.fPvt == m.c.AMFO);
          return;
        } else {
            assert (m.o !in os_sp.fAll);
            assert  m.c !in cs_sp.fAll;
            assert ((os_sp.fPvt == {}) && (cs_sp.fPvt == {}));
            assert (os_sp.fPvt == {})  <==> (cs_sp.fPvt == {});
            assert (os_sp.fPvt == m.o.AMFO) <==> (cs_sp.fPvt == m.c.AMFO);
            return;
        }

        assert false;
        return;
}

//
//     if (m.o in flatten(os)) {
//       assert (exists s <- os :: inside(s,m.o));
//       var s :| (s in os) && (inside(s,m.o));
//       assert m.m[s] in cs;
//       assert inside(m.m[s],m.c);
//       assert m.c in flatten(cs);
//       assert (m.o in flatten(os)) ==> (m.c in flatten(cs));
//     } else {
//       assert m.c !in flatten(cs);
//       assert (m.o !in flatten(os)) ==> (m.c !in flatten(cs));
//     }
//     if (m.c in flatten(cs)) {
//       assert (exists c <- cs :: inside(c,m.c));
//       var c :| (c in cs) && (inside(c,m.c));
//       var s :| (s in os) && (m.m[s] == c);
//       assert inside(s,m.o);
//       assert m.o in flatten(os);
//       assert (m.c in flatten(cs)) ==> (m.o in flatten(os));
//     } else {
//       assert m.c !in flatten(cs);
//       assert (m.c !in flatten(cs)) ==> (m.o !in flatten(os));
//     }
//
// var MO := (m.o in flatten(os));
// var MC := (m.c in flatten(cs));
//         assert MOFO: MO == (m.o in flatten(os));
//         assert MCFC: MC == (m.c in flatten(cs));
// IMPL_RMPL_EEQL( (m.o in flatten(os)), (m.c in flatten(cs)) );
// IMPL_RMPL_EEQL( MO, MC );
// assert MO <==> MC;
//
//         assert MO == (m.o in flatten(os)) by { reveal MOFO; }
//         assert MC == (m.c in flatten(cs)) by { reveal MCFC; }
//
//       assert (m.o in flatten(os)) <==> (m.c in flatten(cs)) by
//        {
//         assert MO <==> MC;
//         assert MO == (m.o in flatten(os)) by { reveal MOFO; }
//         assert MC == (m.c in flatten(cs)) by { reveal MCFC; }
//         assert (m.o in flatten(os)) <==> (m.c in flatten(cs));
//        }






lemma IMPL_RMPL_EEQL(a : bool, b : bool)
   requires a  ==> b
   requires a <==  b
    ensures a <==> b
{}










lemma MAPPING_OUTSIDE(os : Owner, os_sp : FlownerSplit, cs : Owner, cs_sp : FlownerSplit, m : Klon)
//see HACKKING_THRU -
//
   requires AllReady(os_sp.fAll)
   requires AllReady(cs_sp.fAll)
   requires klonCalid(m)

   requires os <= m.m.Keys // requires m.allInKlon(os)
   requires cs == mapThruKlon(os,m)
   requires flownerSplitOK(os,m.o,os_sp)
   requires flownerSplitOK(cs,m.c,cs_sp)
   requires forall o <- os_sp.fOut :: outside(o, m.o) //left out & recalcualted below

    ensures forall o <- os :: klonLine(o,m.m[o],m)
    ensures forall o <- os :: klonGeometry(o,m.m[o],m)
    ensures forall o <- os :: klonIdentity(o,m.m[o],m)
    // ensures forall o : Object <- (os_sp.fOut) :: outside(o,m.o) && (o == m.m[o] != m.o)
    // ensures forall o : Object <- (os_sp.fPvt) | o != m.o :: outside(o,m.o) && (o == m.m[o])
    // ensures ((os_sp.fPvt) > {}) ==> (os_sp.pivot in os_sp.fPvt)
    // ensures ((cs_sp.fPvt) > {}) ==> (cs_sp.pivot in cs_sp.fPvt)

    ensures os_sp.fOut == cs_sp.fOut
//    ensures (os_sp.fPvt - {os_sp.pivot}) == (cs_sp.fPvt - {cs_sp.pivot})
{
     assert klonCalid(m);
     assert klonAllLines(m);
     assert forall o <- os ::
        var k := o; var v := m.m[o];
          && klonLine(k,v,m)
          && klonBound(k,v,m)
          && klonModes(k,v,m)
          && klonGeometry(k,v,m)
          && klonIdentity(k,v,m)
          ;

     assert cs_sp == splitThruKlon(os_sp,m);
     MAP_THRU_KLON(os,cs,m);
     UNPACK_flownerSplitOK(mapThruKlon(os,m),m.c,cs_sp);

     assert os_sp.fOut == collectOutsideAvoiding(os,m.o);
     assert cs_sp.fOut == collectOutsideAvoiding(cs,m.c);
     assert cs_sp.fOut == collectOutsideAvoiding(mapThruKlon(os,m),m.c);
     var lrv := LcollectOutsideAvoiding(os,m.o,m);
     assert lrv == os_sp.fOut;
     assert lrv == cs_sp.fOut;

    assert os_sp.fOut == cs_sp.fOut;

}
//
//      assert AllReady(os_sp.fAll);
//      assert AllReady(cs_sp.fAll);
//      assert klonCalid(m);
//      assert os <= m.m.Keys;
//
//
//
//      forall k <- os_sp.fOut ensures ((outside(k,m.o)) && (m.m[k] == k)) {
//               var v := m.m[k];   reveal UniqueMapEntry();
//            assert outside(k,m.o);
//            assert outside(v,m.c);
//            assert klonLine(k,v,m);
//            assert klonIdentity(k,v,m);
//            assert k != m.o;
//            assert k == v;
//            forall j <- m.m.Keys ensures (true)
//                {
//                   assert UniqueMapEntry(m.m,j);
//                   assert UniqueMapEntry(m.m,k);
//                   assert ((m.m[j] == m.m[k]) ==> (j == k));
//                }
//      }
//
// //      assert forall o <- os_sp.fOut :: outside(o, m.o);
// //      assert forall o <- os_sp.fOut :: klonLine(o,m.m[o],m);
// //        assert forall o <- os_sp.fOut :: klonIdentity(o,m.m[o],m);
// //      assert forall o <- os_sp.fOut :: (outside(o,m.o)) && (m.m[o] == o);
//
//             MAP_THRU_KLON(os,cs,m);
//      assert keysAreMappedToValuesByMap(os,cs,m.m);
//      assert m.allInKlon(os);
//             m.ALL_VALUES_IN_KLON_TOO(os);
//             FLATTEN_IN_KLON(os,m);
// /////assert cs <= m.m.Values;
//   ///assert flatten(cs) <= m.m.Values;  ///tehcniclaly wrong?
// /////assert cs_sp.fOut == cs_Out <= m.m.Values;
//
//
//      forall v <- cs_sp.fOut ensures (true) {
//                   MAP_THRU_KLON(os,cs,m);
// //                MAP_THRU_KLON(os_sp.fOut,cs_sp.fOut,m);
//            assert AllMapEntriesAreUnique(m.m);
//                   ForEverValueThereMustBeAKey(m.m,v);
//            assert exists k <- m.m.Keys :: m.m[k] == v;
//               var k :| (k in m.m.Keys) && (m.m[k] == v);
//            assert klonLine(k,v,m);
//            assert outside(v,m.c);
//            assert outside(k,m.o);
//            assert klonIdentity(k,v,m);
//            assert k != m.o;
//            assert k == v;
//      }
//
//
//
//      assert forall o <- cs_sp.fOut :: outside(o,m.c);
//      assert forall o <- cs_sp.fOut :: exists k <- m.m.Keys :: klonLine(k,o,m);
//      assert forall o <- cs_sp.fOut :: exists k <- m.m.Keys :: klonIdentity(k,o,m);
//      assert forall o <- cs_sp.fOut :: exists k <- m.m.Keys :: (outside(k,m.o));
//      assert forall o <- cs_sp.fOut :: exists k <- m.m.Keys :: k != m.o;
//      assert forall o <- cs_sp.fOut :: exists k <- m.m.Keys :: o == m.m[k];
//
//      assert forall o <- cs_sp.fOut :: exists k <- m.m.Keys :: (m.m[k] == o) && (m.m[k] == k) && (k == o);
//      assert forall o <- cs_sp.fOut :: (m.m[o] == o);
//
//      assert forall o <- os_sp.fOut :: m.m[o] in cs_sp.fOut;
//      assert forall o <- os_sp.fOut :: (m.m[o] == o) && (o in cs_sp.fOut);
//      assert forall o <- os_sp.fOut :: (o in cs_sp.fOut);
//
//      assert forall o <- cs_sp.fOut :: exists k <- m.m.Keys :: (m.m[k] == o) && (k in os_sp.fOut);
//      assert forall o <- cs_sp.fOut :: exists k <- m.m.Keys :: (m.m[k] == o) && (outside(k,m.o));
//      assert forall o <- cs_sp.fOut :: exists k <- m.m.Keys :: (m.m[k] == o) && (o in cs_sp.fOut);
//      assert forall o <- cs_sp.fOut :: exists k <- m.m.Keys :: (m.m[k] == o) && (o in cs_sp.fOut) && (m.m[k] == k);
//
//      assert forall o <- cs_sp.fOut :: (m.m[o] == o) && (o in os_sp.fOut);
//
//
//      assert os_sp.fOut >= cs_sp.fOut;
//      assert os_sp.fOut <= cs_sp.fOut;
//      assert os_sp.fOut == cs_sp.fOut;
//
//






lemma {:verify false} HACKING_OUTSIDE(os : Owner, os_sp : FlownerSplit, cs : Owner, cs_sp : FlownerSplit, m : Klon)
//see HACKKING_THRU -
//
 ///quick hack at combining fOUT  - so we don't need to track the outsideness of the soup, or something.
 ///I think the point is that an owner O >= B  should be OK even if  the "strictly ourside" owners in B
 //i.e things reachable from the soup *wihtout8 being inside the pivot
 //well O could be one owner that *is* inside the pivot which is inside Bl..
 //
 //  e.g. bound =   (pivot, someFullyExyernalObject)
 //  intermrdiate has owners =  (pivot, someFullyExyernalObject)
 //  bottom inherits from intermediate  (see notes) 0n
 //

   requires AllReady(os_sp.fAll)
   requires AllReady(cs_sp.fAll)
   requires klonCalid(m)

   requires m.allInKlon(os)
   requires cs == mapThruKlon(os,m)
   requires flownerSplitOK(os,m.o,os_sp)
   requires flownerSplitOK(cs,m.c,cs_sp)

    ensures forall o <- os :: klonLine(o,m.m[o],m)
    ensures forall o <- os :: klonGeometry(o,m.m[o],m)
    ensures forall o <- os :: klonIdentity(o,m.m[o],m)
    ensures forall o : Object <- (os_sp.fOut) :: outside(o,m.o) && (o == m.m[o] != m.o)

//    ensures forall o <- (os_sp.fOut) :: woodReal(o,m.m[o],m)
    ensures os_sp.fOut  == cs_sp.fOut
{
     assert cs_sp == splitThruKlon(os_sp,m);
     MAP_THRU_KLON(os,cs,m);
     UNPACK_flownerSplitOK(os,m.o,os_sp);

     assert (os_sp.fOut) <= os_sp.fAll <= m.m.Keys;

     assert forall o : Object <- (os_sp.fOut) :: outside(o,m.o) && (o == m.m[o] != m.o);

     UNPACK_flownerSplitOK(mapThruKlon(os,m),m.c,cs_sp);
     var os_Out := os_sp.fOut;
     var cs_Out := cs_sp.fOut;
     assert os_Out == collectOutsideAvoiding(os,m.o) + collectBeyondPivot(os,m.o);
     assert cs_Out == collectOutsideAvoiding(cs,m.c) + collectBeyondPivot(cs,m.c);
//collectBeyondPivot(soup, pivot)

    assert AllReady(os_sp.fAll);
    assert AllReady(cs_sp.fAll);
    assert klonCalid(m);
    assert os <= m.m.Keys;


   assert forall o <- os_sp.fOut :: outside(o, m.o);
   assert forall o <- os_sp.fOut :: m.m[o] == o;

   assert forall o <- cs_sp.fOut :: (outside(o,m.c));
   assert forall o <- cs_sp.fOut :: m.m[o] == o;
   assert forall o <- cs_sp.fOut :: exists k <- m.m.Keys :: klonLine(k,o,m);
   assert forall o <- cs_sp.fOut :: exists k <- m.m.Keys :: (m.m[k] == o)  && (outside(k,m.o)) && (k == o);





    assert os_sp.fOut >= cs_sp.fOut;


    assert os_sp.fOut <= cs_sp.fOut;


}






lemma {:verify false} HACKING_THRU(oo : Owner, m : Klon)
  //NOTE NO ENSURES, no postcondiutiosn!!
 //this versionn adapted from MASTERTY_THRU for some reason1
  decreases allAMFOs(oo), 15
   requires klonCalid(m)
   requires m.allInKlon(oo)
   requires AllReady(oo)
   requires AllReady(mapThruKlon(oo,m))

  //  ensures  (collectOutsideAvoiding(oo,m.o) + flownerExceptPivot(oo,m.o)) ==
  //  (collectOutsideAvoiding(mapThruKlon(oo,m),m.c) + flownerExceptPivot(mapThruKlon(oo,m),m.c))
{
  assert oo <= m.m.Keys;
//  assert flXwnerAll(oo) == flatten(oo) <= m.m.Keys;
  assert flatten(oo) <= m.m.Keys;
  var cc := (mapThruKlon(oo,m));
  var fOX := (collectOutsideAvoiding(oo,m.o) + flownerExceptPivot(oo,m.o));
  var mOX := (collectOutsideAvoiding(cc,m.c) + flownerExceptPivot(cc,m.c));

  assert collectOutsideAvoiding(oo,m.o) <= flatten(oo);
  assert flownerExceptPivot(oo,m.o) <= flatten(oo);
//  assert fOX <= flXwnerAll(oo) == flatten(oo) <= m.m.Keys;
  assert fOX <= flatten(oo) <= m.m.Keys;

  assert forall o <- collectOutsideAvoiding(oo,m.o) :: outside(o,m.o);
  assert forall o <- flownerExceptPivot(oo,m.o) :: outside(o,m.o);
  assert forall o <- fOX :: outside(o,m.o);
  assert forall o <- fOX :: m.m[o] == o;

assert collectOutsideAvoiding(cc,m.c) == mtk(collectOutsideAvoiding(oo,m.o), m);
assert flownerExceptPivot(cc,m.c) == mtk(flownerExceptPivot(oo,m.o), m);

}























lemma {:timeLimit 60} MASTERY_OBJECT(o : Object, m : Klon)
  decreases o.AMFO, 14
   requires o.Ready()
   requires klonCalid(m)
   requires m.objectInKlon(o)
   requires collectObjectStrictlyInside(o,m.o) <= m.m.Keys

    ensures mapThruKlon(collectObjectStrictlyInside(o,m.o),m) == collectObjectStrictlyInside(m.m[o],m.c)
{
   var c  := m.m[o];
   var mc := mapThruKlon(collectObjectStrictlyInside(o,m.o),m);
   var cm := collectObjectStrictlyInside(c,m.c);

  if (not(strictlyInside(o,m.o)))
    {
      assert (not(strictlyInside(c,m.c)));
      assert collectObjectStrictlyInside(o,m.o) == {};
      assert mapThruKlon(collectObjectStrictlyInside(o,m.o),m) == {};
      assert collectObjectStrictlyInside(c,m.c) == {};
      assert {} == mc == cm;
      return;
    }

  assert (strictlyInside(o,m.o));
  assert (strictlyInside(c,m.c));

  assert collectObjectStrictlyInside(o,m.o) == {o} + collectStrictlyInside(o.owner,m.o)
      by {
        assert collectObjectStrictlyInside(o,m.o) == (if (not(strictlyInside(o,m.o))) then ({}) else ({o}+collectStrictlyInside(o.owner,m.o)));
        assert (strictlyInside(o,m.o));
        assert collectObjectStrictlyInside(o,m.o) == {o} + collectStrictlyInside(o.owner,m.o);
      }

  assert collectObjectStrictlyInside(c,m.c) == {c} + collectStrictlyInside(c.owner,m.c);
  assert cm == {c} + collectStrictlyInside(c.owner,m.c);

  assert mapThruKlon(collectObjectStrictlyInside(o,m.o),m)
     == mapThruKlon({o}  + collectStrictlyInside(o.owner,m.o),m)
     == mapThruKlon({o},m) + mapThruKlon(collectStrictlyInside(o.owner,m.o),m)
     == {c} + mapThruKlon(collectStrictlyInside(o.owner,m.o),m)
       by {
            FLATTEN_SUMS(
              {o},  collectStrictlyInside(o.owner,m.o),
             ({o} + collectStrictlyInside(o.owner,m.o)),
              m);
            MAPPEN_ONE(o,m);
       }

  assert mc == {c} + mapThruKlon(collectStrictlyInside(o.owner,m.o),m);

  assert c.owner == mapThruKlon(o.owner, m) by
    { assert klonLine(o,c,m);
      assert klonIdentity(o,c,m);
      assert strictlyInside(o,m.o);
      assert o != m.o;
      assert c.owner == mapThruKlon(o.owner, m);
    }

  assert cm == {c} + collectStrictlyInside(mapThruKlon(o.owner, m),m.c);

  MASTERY_THRU(o.owner, m);

  assert       mapThruKlon(collectStrictlyInside(o.owner,m.o),m) ==       collectStrictlyInside(mapThruKlon(o.owner, m),m.c);
  assert {c} + mapThruKlon(collectStrictlyInside(o.owner,m.o),m) == {c} + collectStrictlyInside(mapThruKlon(o.owner, m),m.c);

  assert mc == cm;
  assert mapThruKlon(collectObjectStrictlyInside(o,m.o),m) == collectObjectStrictlyInside(m.m[o],m.c);
}


lemma {:timeLimit 10} MASTERY_THRU(oo : Owner, m : Klon)
  decreases allAMFOs(oo), 15
   requires klonCalid(m)
   requires m.allInKlon(oo)
   requires AllReady(oo)
   requires AllReady(mapThruKlon(oo,m))
   requires oo <= m.m.Keys

    ensures mapThruKlon(collectStrictlyInside(oo,m.o),m) == collectStrictlyInside(mapThruKlon(oo,m),m.c)
{
   assert collectStrictlyInside(oo,m.o) <= m.m.Keys;

  var mc := mapThruKlon(collectStrictlyInside(oo,m.o),m);
  var cm := collectStrictlyInside(mapThruKlon(oo,m),m.c);

  forall o <- oo ensures (mapThruKlon(collectObjectStrictlyInside(o,m.o),m) == collectObjectStrictlyInside(m.m[o],m.c))
      {
      var c := m.m[o];
      var omc := mapThruKlon(collectObjectStrictlyInside(o,m.o),m);
      var ocm := collectObjectStrictlyInside(m.m[o],m.c);
      assert o.Ready();
      assert klonCalid(m);
      assert m.objectInKlon(o);
      assert c == m.m[o];
      assert collectObjectStrictlyInside(o,m.o) <= m.m.Keys;



      MASTERY_OBJECT(o, m) by {
                                GOING_DOWN(oo,o);
                                assert (allAMFOs(oo),15 decreases to o.AMFO,14);
                              }
      assert (mapThruKlon(collectObjectStrictlyInside(o,m.o),m) == collectObjectStrictlyInside(m.m[o],m.c));
      }

   assert mc == cm;
   assert mapThruKlon(collectStrictlyInside(oo,m.o),m) == collectStrictlyInside(mapThruKlon(oo,m),m.c);

}






lemma M4K(os : Owner, ob : Owner, cs : Owner, cb : Owner, m : Klon)
 // this is technically *wrong* or rather it's not the whole story
 // you can't make the arguments just the whole lot and call it done!
 // the mainline is flatten(os) >= flatten(ob) for starters
 // but if we can't get this, we can't get the rest.
 // this shoudl work on "inside" which is the one thing currently missing...
 //
 //in spite of that long long rant above - it ran first time 3 Oct 2026
 //
  // requires AllReady(os)  //actually
  // requires AllReady(ob)
  // requires AllReady(cs)
  // requires AllReady(cb)

  requires m.m.Keys >= os
  requires m.m.Keys >= ob

  requires os >= ob
  requires cs == mtk(os,m)  // or should this be woodFood someting-or-othetr
  requires cb == mtk(ob,m)

   ensures cs >= cb
{}




























  lemma {:timeLimit 20} INSIDE_PARALLEL(o0 : Object, o1 : Object, c0 : Object, c1 : Object, m : Klon)
 // o0 & o1 are inside the pivot; cloned to c0 and c1
 // o0 is inside o1; ensures c0 inside c1...
 //  "CLXNING_PRESERVES_INSIDE"??
 //verifies 25Nov2026
 decreases o0.AMFO
  requires o0.Ready()
  requires o1.Ready()
  requires c0.Ready()
  requires c1.Ready()
  requires o0 in m.m.Keys
  requires o1 in m.m.Keys
  requires klonCalid(m)
  requires c0 == m.m[o0]
  requires c1 == m.m[o1]

  requires strictlyInside(o0,m.o)
  requires strictlyInside(o1,m.o)
  requires inside(o0,o1)

   ensures strictlyInside(c0,m.c)
   ensures strictlyInside(c1,m.c)
   ensures inside(c0,c1)

  {
    if (o0 == o1) { assert o0 == o1;           assert inside(o0,o1);
                    assert m.m[o0] == m.m[o1]; assert inside(c0,c1);
                    return;  }

    assert o0 != o1;     assert c0 != c1;

    //shoudl this also be WOOD_FOOD?  - is the c0.owner conclusion the important one?
    assert klonLine(o0,c0,m);
    assert klonIdentity(o0,c0,m);
    assert (o0 != m.o) && (not(outside(o0,m.o)));
    assert strictlyInside(c0,m.c);
    assert (o0 != m.o) && (o0 != c0);
    assert c0.owner == mapThruKlon(o0.owner,m);

    if (o1 in o0.owner)
      {
        assert c1 in c0.owner;
        assert inside(c0,c1);
        return;
      }

    assert inside(o0,o1);
    ThereIsALightThatNeverGoesOut(o0,o1);
    var oo := YouCan'tGetThereFromHereBut(o0,o1);
    INSIDE_PARALLEL(oo,o1,m.m[oo],c1,m);
  }



lemma CARREDEUX(
      oo : Owner, oo_sp : FlownerSplit,
      co : Owner, co_sp : FlownerSplit,
      m  : Klon)
  requires klonCalid(m)

  requires AllReady(flatten(oo))
  requires AllReady(flatten(co))

  requires oo  == oo_sp.soup
  requires co  == co_sp.soup

  requires m.o == oo_sp.pivot
  requires m.c == co_sp.pivot

  requires m.m.Keys >= oo

  requires flownerSplitOK(oo,m.o,oo_sp)
  requires co_sp == splitThruKlon(oo_sp,m)

   ensures flownerSplitOK(co,m.c,co_sp)
{}































lemma CARREFOUR(
      oo : Owner, oo_sp : FlownerSplit, ob : Bound, ob_sp : FlownerSplit,
      co : Owner, co_sp : FlownerSplit, cb : Bound, cb_sp : FlownerSplit,
      m  : Klon)
  requires klonCalid(m)

  requires AllReady(flatten(oo))
  requires AllReady(flatten(ob))
  requires AllReady(flatten(co))
  requires AllReady(flatten(cb))

  requires oo == oo_sp.soup
  requires ob == ob_sp.soup
  requires co == co_sp.soup
  requires cb == cb_sp.soup

  requires m.o == oo_sp.pivot == ob_sp.pivot
  requires m.c == co_sp.pivot == cb_sp.pivot

  requires m.m.Keys >= oo
  requires m.m.Keys >= ob

  requires flownerSplitOK(oo,m.o,oo_sp)
  requires flownerSplitOK(ob,m.o,ob_sp)

  requires co_sp == splitThruKlon(oo_sp,m)
  requires cb_sp == splitThruKlon(ob_sp,m)

  requires flatten(oo) >= flatten(ob)
  requires stupidlyHappy(oo,ob,m.o)
  requires boundsOK(oo,ob)

////YBOUNDEN & BLACKBROOK
  requires AllReady(oo_sp.fAll)
  requires AllReady(ob_sp.fAll)
  requires oo_sp.pivot.Ready()
  requires ob_sp.pivot.Ready()
  requires split01(oo_sp,ob_sp)

  requires trollsBetterMindTheirOwnfFuckingBusiness(oo_sp.soup,ob_sp.soup,oo_sp.pivot)



   ensures flownerSplitOK(co,m.o,co_sp)
   ensures flownerSplitOK(cb,m.c,cb_sp)

   ensures co_sp.fSin >= cb_sp.fSin
   ensures co_sp.fPvt >= cb_sp.fPvt
   ensures co_sp.fOut >= cb_sp.fOut
   ensures co_sp.fAll >= cb_sp.fAll

   ensures flatten(co) >= flatten(cb)
   ensures stupidlyHappy(co,cb,m.c)
  //  ensures boundsOK(co,cb)

{
  CARREDEUX(oo,oo_sp,co,co_sp,m);
  CARREDEUX(ob,ob_sp,cb,cb_sp,m);

  assert co_sp == splitThruKlon(oo_sp,m);
  assert cb_sp == splitThruKlon(ob_sp,m);

  MAP_THRU_KLON(oo,co,m);
  MAP_THRU_KLON(ob,cb,m);
//
//   UNPACK_flownerSplitOK(oo,m.o,oo_sp);
//          assert oo_sp.fSin == collectStrictlyInside(oo,m.o);
//   UNPACK_flownerSplitOK(ob,m.o,ob_sp);
//          assert ob_sp.fSin == collectStrictlyInside(ob,m.o);
//   UNPACK_flownerSplitOK(co,m.c,co_sp);
//          assert co_sp.fSin == collectStrictlyInside(co,m.c);
//   UNPACK_flownerSplitOK(cb,m.c,cb_sp);
//          assert cb_sp.fSin == collectStrictlyInside(cb,m.c);


  YBOUNDEN(oo_sp, ob_sp);

    assert (oo_sp.fSin >= ob_sp.fSin);
    assert (oo_sp.fOut >= ob_sp.fOut);
    assert (oo_sp.fPvt >= ob_sp.fPvt);


//  collectStrictlyInside_MONOTONIC(co,cb,m.c);  // flatten(co) >= flatten(cb)
    //that's very much the wrong thing - that's what we're trying to PROVE...
//
//   assert oo_sp.fSin >= ob_sp.fSin;
//   assert forall o <- ob_sp.fSin :: o in oo_sp.fSin;.
//
 HALIFAX(oo_sp.soup,oo_sp.pivot);
 HALIFAX(ob_sp.soup,ob_sp.pivot);
 HALIFAX(co_sp.soup,co_sp.pivot);
 HALIFAX(cb_sp.soup,cb_sp.pivot);

MAPPING_INSIDE(oo,oo_sp, co,co_sp,  m);
MAPPING_INSIDE(ob,ob_sp, cb,cb_sp,  m);
    assert (co_sp.fSin >= cb_sp.fSin);


MAPPING_OUTSIDE(oo,oo_sp, co,co_sp,  m);
MAPPING_OUTSIDE(ob,ob_sp, cb,cb_sp,  m);
// assert (oo_sp.fOut >= ob_sp.fOut);.
   assert (co_sp.fOut >= cb_sp.fOut);



MAPPING_PIVOT(oo,oo_sp, co,co_sp,  m);
MAPPING_PIVOT(ob,ob_sp, cb,cb_sp,  m);

  assert oo_sp.fPvt >= ob_sp.fPvt;
  assert oo_sp.pivot == ob_sp.pivot;
  assert co_sp.pivot == cb_sp.pivot;
  assert co_sp.soup == mapThruKlon(oo_sp.soup, m);
  assert cb_sp.soup == mapThruKlon(ob_sp.soup, m);
  assert split01(oo_sp,ob_sp);
  assert (oo_sp.fPvt == {})  <==> (co_sp.fPvt == {});
  assert (oo_sp.fPvt == oo_sp.pivot.AMFO) <==> (co_sp.fPvt == co_sp.pivot.AMFO);

MAPPING_PIVOT_FOUR(oo_sp,ob_sp,co_sp,cb_sp, m);
}

lemma MAPPING_PIVOT_FOUR(oo_sp : FlownerSplit, ob_sp : FlownerSplit, co_sp : FlownerSplit, cb_sp : FlownerSplit, m : Klon)

  requires oo_sp.fPvt >= ob_sp.fPvt

  requires oo_sp.pivot == ob_sp.pivot
  requires co_sp.pivot == cb_sp.pivot
  requires m.m.Keys >= oo_sp.soup
  requires m.m.Keys >= ob_sp.soup
  requires co_sp.soup == mapThruKlon(oo_sp.soup, m)
  requires cb_sp.soup == mapThruKlon(ob_sp.soup, m)
  requires split01(oo_sp,ob_sp)

  requires (oo_sp.fPvt == {})  <==> (co_sp.fPvt == {})
  requires (oo_sp.fPvt == oo_sp.pivot.AMFO) <==> (co_sp.fPvt == co_sp.pivot.AMFO)

   ensures co_sp.fPvt >= cb_sp.fPvt
 {
   if (oo_sp.fPvt == {}) {
     assert oo_sp.fPvt == {};
     assert oo_sp.pivot !in oo_sp.fAll;
     assert co_sp.pivot !in co_sp.fAll;
     assert co_sp.fPvt == cb_sp.fPvt == {};
     assert co_sp.fPvt >= cb_sp.fPvt;
     return;
   }

  assert oo_sp.fPvt == oo_sp.pivot.AMFO;
  assert co_sp.fPvt == co_sp.pivot.AMFO;

   if (ob_sp.fPvt == {}) {
     assert cb_sp.fPvt == {};
     assert co_sp.fPvt >= cb_sp.fPvt;
     return;
   }

    assert ob_sp.fPvt == ob_sp.pivot.AMFO;
    assert cb_sp.fPvt == cb_sp.pivot.AMFO;
    assert co_sp.fPvt >= cb_sp.fPvt;

  assert (co_sp.fPvt >= cb_sp.fPvt);
}









lemma FUCKED(o0 : Owner, o1 : Owner, o2 : Owner, b0 : Owner, b1 : Owner, b2 : Owner)
  //set >= monotonic over disjoint splts and through joint sum
  requires o0 >= b0
  requires (o1+o2) >= (b1+b2)
  requires o0 !! (o1+o2)
  requires b0 !! (b1+b2)
   ensures (o0+o1+o2) >= (b0+b1+b2)
   {}



lemma {:timeLimit 15} FLOWER_JOIN_All(oo : Owner, ob : Bound, pivot : Object)
 //given the vartious components are >=, conclude Foo >= Fob,
 //just a nice? version of FLOWER_JOIN_H without the typo
  requires AllReady(flatten(oo))
  requires AllReady(flatten(ob))
  requires pivot.Ready()
  requires collectStrictlyInside(oo,pivot)  >= collectStrictlyInside(ob,pivot)
  requires collectBeyondPivot(oo,pivot)     >= collectBeyondPivot(ob,pivot)
  requires collectOutsideAvoiding(oo,pivot) >= collectOutsideAvoiding(ob,pivot)

   ensures collectStrictlyInside(oo,pivot) + (collectBeyondPivot(oo,pivot) + collectOutsideAvoiding(oo,pivot)) >=
           collectStrictlyInside(ob,pivot) + (collectBeyondPivot(ob,pivot) + collectOutsideAvoiding(ob,pivot))

  //  ensures flatten(oo) >= collectStrictlyInside(oo,pivot) + (collectBeyondPivot(oo,pivot) + collectOutsideAvoiding(oo,pivot))
  //  ensures flatten(oo) <= collectStrictlyInside(oo,pivot) + (collectBeyondPivot(oo,pivot) + collectOutsideAvoiding(oo,pivot))
  //  ensures flatten(ob) == collectStrictlyInside(ob,pivot) + (collectBeyondPivot(ob,pivot) + collectOutsideAvoiding(ob,pivot))
   ensures flatten(oo) >= flatten(ob)

   ensures (collectBeyondPivot(oo,pivot) + collectStrictlyInside(oo,pivot) + collectOutsideAvoiding(oo,pivot)) == flatten(oo)
   ensures (collectBeyondPivot(ob,pivot) + collectStrictlyInside(ob,pivot) + collectOutsideAvoiding(ob,pivot)) == flatten(ob)
//   ensures stupidlyHappy(oo,ob,pivot)
   {
    FUCKED(collectStrictlyInside(oo,pivot), collectBeyondPivot(oo,pivot), collectOutsideAvoiding(oo,pivot),
           collectStrictlyInside(ob,pivot), collectBeyondPivot(ob,pivot), collectOutsideAvoiding(ob,pivot)) ;

    COLNE(oo,pivot);
    assert collectStrictlyInside(oo,pivot) + collectOutsideAvoiding(oo,pivot) == collectOwnerAvoiding(oo,pivot);
    COLNE(ob,pivot);
    assert collectStrictlyInside(ob,pivot) + collectOutsideAvoiding(ob,pivot) == collectOwnerAvoiding(ob,pivot);


   HULL(oo,pivot);
   assert (collectBeyondPivot(oo,pivot) + collectOwnerAvoiding(oo,pivot)) == flatten(oo);
   HULL(ob,pivot);
   assert (collectBeyondPivot(ob,pivot) + collectOwnerAvoiding(ob,pivot)) == flatten(ob);

   A6(collectStrictlyInside(oo,pivot), collectOutsideAvoiding(oo,pivot), collectOwnerAvoiding(oo,pivot), collectBeyondPivot(oo,pivot), flatten(oo));
   A6(collectStrictlyInside(ob,pivot), collectOutsideAvoiding(ob,pivot), collectOwnerAvoiding(ob,pivot), collectBeyondPivot(ob,pivot), flatten(ob));



   assert (collectBeyondPivot(oo,pivot) + collectStrictlyInside(oo,pivot) + collectOutsideAvoiding(oo,pivot)) == flatten(oo);
   assert (collectBeyondPivot(ob,pivot) + collectStrictlyInside(ob,pivot) + collectOutsideAvoiding(ob,pivot)) == flatten(ob);

   }

lemma A6(a : Owner, b : Owner, c : Owner, d : Owner, f : Owner)
  requires a + b == c
  requires d + c == f
   ensures d + a + b == f
   {}




















function  splitThruKlon(split : FlownerSplit, m : Klon) : (cc : FlownerSplit)
 //this doesn't acutally jmove the split across the map
 //**it just recaloculates from scratch? */
 //
 //what I think I meant is (Sep 2026 26)
 //that this returns an OK split
 //but that it does not characterize the relationship
 //between the two slides of the split
  requires AllReady(flatten(split.soup)) && klonCalid(m)
  requires flownerSplitOK(split.soup,m.o,split)
  requires split.pivot == m.o
  requires m.m.Keys >= split.soup
//pivot in  requires split.pivot in flatten(soup)  // 25 Oct 2026 - added this to  //pivot in
   ensures cc.Valid()
   ensures cc == flownerSplit(mapThruKlon(split.soup,m),m.c)
   ensures     flownerSplitOK(mapThruKlon(split.soup,m),m.c,cc)
   ensures cc.pivot == m.c
   ensures cc.soup  == mapThruKlon(split.soup,m)
   reads m.hns()
   {
       var coup := mapThruKlon(split.soup,m);
       var pivot := m.c;
 //pivot in      assert m.o in flatten(soup);
       assert m.c == m.m[m.o];
  //pivot in     assert m.c in flatten(coup);
   //pivot in    assert pivot in flatten(coup);
       var cc := flownerSplit(coup,pivot);
       cc
}




//lemmers




lemma DOUBLE_SPLIT_OnlyPivot(os : Owner, cs : Owner, os_sp : FlownerSplit, cs_sp : FlownerSplit, m : Klon)
 //verified 21Sep2026
  requires AllReady(flatten(os)) && AllReady(flatten(cs))
  requires klonCalid(m)
  requires m.m.Keys >= os
  requires cs == mapThruKlon(os,m)
  requires flownerSplitOK(os, m.o, os_sp)
  requires flownerSplitOK(cs, m.c, cs_sp)
   ensures os_sp.fAll == flatten(os)
   ensures cs_sp.fAll == flatten(cs)
   ensures os_sp.fPvt == collectBeyondPivot(os, m.o)
   ensures cs_sp.fPvt == collectBeyondPivot(cs, m.c)

   ensures (os_sp.pivot  in os_sp.fAll) ==> (os_sp.fPvt == os_sp.pivot.AMFO)
   ensures (os_sp.pivot !in os_sp.fAll) ==> (os_sp.fPvt == {})
   ensures (os_sp.pivot  in os_sp.fAll) ==> (cs_sp.fPvt == cs_sp.pivot.AMFO)
   ensures (os_sp.pivot !in os_sp.fAll) ==> (cs_sp.fPvt == {})

//   ensures os_sp.fPvt == (if (m.o in os_sp.fAll) then (m.o.AMFO) else {})
 {
FLOWNER_SHORTCUT_OnlyBeyond(os, m.o, os_sp.fPvt);
   assert os_sp.fPvt == collectBeyondPivot(os, m.o);
 LEMMA_collectBeyondPivot1(os, m.o, os_sp.fPvt);

   assert (m.o  in os_sp.fAll) ==> (os_sp.fPvt == m.o.AMFO);
   assert (m.o !in os_sp.fAll) ==> (os_sp.fPvt == {});
   if (m.o in os_sp.fAll) { assert os_sp.fPvt == m.o.AMFO; } else { assert os_sp.fPvt == {}; }
//   assert os_sp.fPvt == (if (m.o in os_sp.fAll) then (m.o.AMFO) else {});

  assert (m.o in os_sp.fAll) ==> (m.c in cs_sp.fAll);   //pivot in fAll - not this is not MANDATORY

FLOWNER_SHORTCUT_OnlyBeyond(cs, m.c, cs_sp.fPvt);
   assert cs_sp.fPvt == collectBeyondPivot(cs, m.c);
 LEMMA_collectBeyondPivot1(cs, m.c, cs_sp.fPvt);

  //from older version
  //  assert os_sp.fSin == flownerStrictlyInside(os,m.o);
  //  assert cs_sp.fSin == flownerStrictlyInside(cs,m.c);

 }

















































lemma collectObjectStrictlyInside_LEMMA1z_noall(o : Object, pivot : Object)
  //if I'm inside I should be in collectObjectStrictlyInside
  //given this one, why do I need all the other shit I'm doing
  //to prove shit?
  //see eg  argh_LEMMA13_noall
  decreases o.AMFO
   requires o.Ready()
   // ensures forall oo <- argh(o) | strictlyInside(oo,pivot) :: oo in collectObjectStrictlyInside(o, pivot)

    ensures (set oo <- argh(o) | strictlyInside(oo,pivot)) <= collectObjectStrictlyInside(o, pivot)
    ensures (set oo <- argh(o) | strictlyInside(oo,pivot)) >= collectObjectStrictlyInside(o, pivot)
    ensures (set oo <- argh(o) | strictlyInside(oo,pivot)) == collectObjectStrictlyInside(o, pivot)

    ensures (set oo <- argh(o) | strictlyInside(oo,pivot)) <= arghStrictlyInside(o, pivot)
    ensures (set oo <- argh(o) | strictlyInside(oo,pivot)) >= arghStrictlyInside(o, pivot)
    ensures (set oo <- argh(o) | strictlyInside(oo,pivot)) == arghStrictlyInside(o, pivot)

    ensures arghStrictlyInside(o,pivot) == collectObjectStrictlyInside(o, pivot)
   {
    forall oo <- argh(o) | strictlyInside(oo,pivot) ensures ( oo in collectObjectStrictlyInside(o, pivot) )  {
       assert o.Ready();
       assert oo in argh(o);
       assert strictlyInside(oo,pivot);
       collectObjectStrictlyInside_LEMMA1o_noall(o,pivot,oo);
       assert oo in collectObjectStrictlyInside(o, pivot);
      }

   forall  oo <- collectObjectStrictlyInside(o, pivot) ensures (oo in (set oo <- argh(o) | strictlyInside(oo,pivot))) {
      assert o.Ready();
      assume oo.Ready();
      assert oo in argh(o);
      assert strictlyInside(oo,pivot);
      assert oo in (set oo <- argh(o) | strictlyInside(oo,pivot));


      }

    }



lemma collectObjectStrictlyInside_LEMMA1o_noall(o : Object, pivot : Object, x : Object)
  //if x is inside x should be in collectObjectStrictlyInside
  decreases o.AMFO, 2
   requires o.Ready()
   requires x in argh(o)
   requires strictlyInside(x,pivot)
    ensures x in collectObjectStrictlyInside(o, pivot)
   {
      if (x == o) {assert x in collectObjectStrictlyInside(o, pivot); return;}
      assert x != o;
      assert exists oo <- o.owner, xx <- argh(oo) :: x == xx;
      assert exists oo <- o.owner :: x in collectObjectStrictlyInside(oo, pivot);
    }





// lemmers


//{:timeLimit 60}
lemma FLOWNER_ALL_COLLECT_StrictlyInside(soup : OWNR, pivot : Object)
 decreases allAMFOs(soup), 2
  requires AllReady(flatten(soup)) && pivot.Ready()
   ensures collectStrictlyInside(soup,pivot) <= flatten(soup)
  //  ensures allStrictlyInside(flatten(soup),pivot) == collectStrictlyInside(soup,pivot)
  //  ensures allStrictlyInside(flatten(soup),pivot) == collectStrictlyInside(soup,pivot)

   ensures collectStrictlyInside(soup,pivot) == collectStrictlyInside(soup,pivot)
{
 forall o <- soup
    ensures (collectStrictlyInside({o},pivot) == collectObjectStrictlyInside(o, pivot)) //by
    { assert allAMFOs(soup) nonincreases to o.AMFO;
      assert 2 decreases to 1;
      assert (allAMFOs(soup),2  nonincreases to o.AMFO,1);
      FLOWNER_ALL_COLLECT_StrictlyInside2(o,pivot); }

 assert forall o <- soup :: collectObjectStrictlyInside(o,pivot) <= collectStrictlyInside(soup,pivot);


 assert forall o <- collectStrictlyInside(soup,pivot) ::
    exists s <- soup :: o in s.AMFO;
 assert forall o <- collectStrictlyInside(soup,pivot) ::
    exists s <- soup :: o in collectObjectStrictlyInside(s,pivot);
//  assert forall o <- collectStrictlyInside(soup,pivot) ::
//     o in (set s <- soup, ss <- collectObjectStrictlyInside(s,pivot) :: ss);

}


lemma {:timeLimit 10} FLOWNER_ALL_COLLECT_StrictlyInside2(o : Object, pivot : Object)
  ///verifies Tue 27 Oct 2026
 decreases o.AMFO, 1
  requires o.Ready() && pivot.Ready()
   ensures collectStrictlyInside({o},pivot) == collectObjectStrictlyInside(o, pivot)
 {
   if (not(strictlyInside(o,pivot)))
    {
      assert collectObjectStrictlyInside(o, pivot) == {};
      assert collectStrictlyInside({o},pivot) == {};
      assert  collectStrictlyInside({o},pivot) == collectObjectStrictlyInside(o, pivot);
      return;
    }
  assert strictlyInside(o,pivot);
  assert o in collectStrictlyInside({o},pivot);
  assert o in collectObjectStrictlyInside(o, pivot);
  assert AllReady(flatten(o.owner));
  Object.RettyBetty(o.owner);
  FLOWNER_ALL_COLLECT_StrictlyInside(o.owner,pivot);

  assert collectStrictlyInside({o},pivot) == collectObjectStrictlyInside(o, pivot);
}






///the magic lines?
// assert forall oo <- soup :: (set ooo <- collectStrictlyInside({oo},pivot) :: ooo) == (set ooo <- collectStrictlyInside({oo},pivot) :: ooo);
// assert (set oo <- soup, ooo <- (set x <- collectStrictlyInside({oo},pivot)) :: ooo) == (set oo <- soup, ooo <- collectStrictlyInside({oo},pivot) :: ooo);
// assert (set oo <- soup, ooo <- collectStrictlyInside({oo},pivot) :: ooo) == (set oo <- soup, ooo <- collectStrictlyInside({oo},pivot) :: ooo);
//























lemma GOING_DOWN(oo : Owner, o : Object)
    requires oo > {}
    requires o in oo
     ensures allAMFOs(oo) >= o.AMFO
     ensures allAMFOs(oo) nonincreases to o.AMFO
     ensures 15 decreases to 14
     ensures (allAMFOs(oo), 15 decreases to o.AMFO, 14)
{}


//forall x <- flatten(soup) && strictlyInside(x,pivot) ::  m.m[x] in flatten(coup) && strictlyInside(m.m[x], other-pivot))
//forall x <- flatten(coup) && strictlyInside(x,pivot) ::  unm(x) in flatten(soup) && strictlyInside(unm(x) , other-pivot))


lemma FLATTEN_ONE(o : Object)
  requires o.Ready()
  ensures flatten({o}) == {o} + flatten(o.owner) == o.AMFO
{}

lemma FLATTEN_SUMS(a : Owner, b : Owner, c : Owner, m : Klon)
  //just say  FLATTEN_SUMS(done,{next},done+{next},m);

  requires a+b == c
  requires (a+b+c) <= m.m.Keys
  ensures flatten(a) + flatten(b) == flatten(a+b)
  ensures mapThruKlon(a,m) + mapThruKlon(b,m) == mapThruKlon(a+b,m)
  ensures mapThruKlon(a+b,m) == mapThruKlon(a,m) + mapThruKlon(b,m)
  ensures flatten(mapThruKlon(a,m)) + flatten(mapThruKlon(b,m)) == flatten(mapThruKlon(a+b,m))
  ensures flatten(mapThruKlon(a+b,m)) == flatten(mapThruKlon(a,m)) + flatten(mapThruKlon(b,m))
{}



lemma MAPPEN_ONE(o : Object, m : Klon)
 //shitteth has been throwth at the wallth and it sticketh
 //proves in the UI - 27Oct 2026
  requires o.Ready()
  requires o in m.m.Keys
  requires klonReady(m)
  requires klonCalid(m)
   ensures (set x <- {o} :: m.m[x]) == {m.m[o]}
   ensures mtk({o},m) == {m.m[o]}
   ensures mapThruKlon({o},m) == {m.m[o]}
{
  LemmaSingletonSize({o},o);
  assert IsSingleton({o});
  var z := ExtractFromSingleton({o});
  assert z == o;
  assert {z} == {o};
  MAP_ONE_KLON(o,m);
  assert (set x <- {o} :: m.m[x]) == {m.m[o]};
  assert forall x <- {o} :: x == o;
  assert o in m.m.Keys;
  MAP_ONE_KLON(o,m);
  assert {m.m[o]} == (set x <- {o} :: m.m[x]);
  MAP_THRU_KLON({o},{m.m[o]},m);
  assert mapThruKlon({o},m) == {m.m[o]};
  var os := {o};
  MTK_THRU_KLON(os,m);
  assert mapThruKlon(os,m) == mtk(os,m);
}

lemma MAP_ONE_KLON(o : Object, m : Klon)
 requires o in m.m.Keys
  ensures {m.m[o]} == mtk({o},m)
  ensures (set x <- {o} :: m.m[x]) == {m.m[o]}
  {}

lemma {:verify false} XXXSTRICKTLY_OUTSIDE_IN_SOUP(soup : Owner, o : Object, pivot : Object, owner : Object)
  requires AllReady(flatten(soup))
  requires o.Ready()
  requires pivot.Ready()
  requires owner.Ready()
  requires owner in collectOutsideAvoiding(soup, pivot)
  requires inside(o, owner)
  requires o in soup

   ensures forall s <- soup | outside(s,pivot) ::
             forall owner <- s.AMFO | outside(owner,pivot) ::
               owner in collectOutsideAvoiding(soup, pivot)

   // ensures forall s <- soup, owner <- collectOutsideAvoiding(soup, pivot) :: outside(owner,pivot) &&  outside(s,pivot) && inside(s,owner)

   ensures forall owner <- collectOutsideAvoiding(soup, pivot) ::
      exists s <- soup :: (
        && (outside(s,pivot))
        && (outside(owner,pivot))
        && (inside(s,owner))
      )


//   ensures forall owner <- flatten(soup) :: exists s <- soup ::  &&

   ensures owner in flatten(soup)
   ensures o in soup
   ensures outside(owner,pivot)
   {
     var Out := (set o <- soup, owner <- o.AMFO | PART_INSIDE_OWNER(soup,pivot); ownerStrictlyOutside(o,pivot,owner) :: owner);
     assert owner in Out;
   }
