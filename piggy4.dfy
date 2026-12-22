include "Ownership.dfy"
include "Bound.dfy"
include "Ownership-Flatten.dfy"
include "Set-Lemmata.dfy"


//moreElementsReaching
//supersetReaching
//collectOwnerReaching - all owners up to the pivot. (hmm., do I really want to bind to that?  why not?)

ghost predicate recOwnerReaching(aa : Owner, bb : Owner, pivot : Object) : (rv : bool)
  //recursive version of supersetReaching - collectOwnerReaching(aa,pivot) >= collectOwnerReaching(bb,pivot)
  //or gfrom earlier versions,s this subsumes hazelburn, longrow4,
  decreases flatten(aa), 400
    requires AllReady(flatten(aa))
    requires AllReady(flatten(bb))
    requires pivot.Ready()

    // ensures rv <==> ( campbelltown(aa,bb,pivot))n
    // ensures rv <==> (forall b <- flatten(bb) :: b in flatten(aa))
    // ensures rv <==> (flatten(aa) >= flatten(bb))
    // ensures rv <==> (interior(aa,bb))
{ forall b <- collectOwnerReaching(bb,pivot) :: recObjectReachingOwner(aa,b,aa,pivot) }



ghost predicate recObjectReachingOwner(aa : Owner, b : Object, orig : Owner, pivot : Object) : (rv : bool)
 decreases flatten(aa), 300
 //recursive version of flatten(oa) >= flatten(ob)
  requires AllReady(flatten(aa))
  requires b.Ready()
  requires AllReady(flatten(orig))
  requires pivot.Ready()

  requires flatten(orig) >= flatten(aa)
   ensures forall a <- aa :: flatten(orig) >= flatten({a})
   ensures rv ==> exists a <- aa :: inside(a,b)
   ensures rv ==> (b in collectOwnerReaching(aa,pivot))

//  requires collectOwnerReaching(orig,pivot) >= collectOwnerReaching(aa,pivot)
     {
   //       assert forall a <- collectOwnerReaching(aa,pivot) :: a in collectOwnerReaching(orig,pivot);
      assert forall a <- flatten(aa) :: a in flatten(orig);

           && (exists a <- aa     :: inside(a,b) && recObjectReachingObject(a, b, orig, pivot))
           && (var a :| (a in aa) && inside(a,b);   recObjectReachingObject(a, b, orig, pivot))
     }

ghost predicate recObjectReachingObject(a : Object, b : Object, orig : Owner, pivot : Object) : (rv : bool)
 decreases a.AMFO, 50
 //recursive version of b in flatten(oa) &&  a in flatten(oa5) && insiade(a,b)3
  requires a.Ready()
  requires b.Ready()
  requires AllReady(flatten(orig))
  requires pivot.Ready()
//  requires a in collectOwnerReaching(orig,pivot)
  // requires collectOwnerReaching(orig,pivot) >= collectOwnerReaching({a},pivot)
  requires flatten(orig) >= flatten({a})
   ensures flatten(orig) >= flatten(a.owner)
  ensures rv ==> (a in flatten(orig))
  ensures rv ==> inside(a,b)
  ensures rv ==> (b in collectObjectOwnerReaching(a,pivot))
    { || (a==b)
//    || ((a != pivot) && (COLLECT_REACHING2(a,b,orig,pivot); (recObjectReachingOwner(a.owner,b,orig,pivot))))
      || ((a != pivot) && (recObjectReachingOwner(a.owner,b,orig,pivot)))
    }








lemma FLAT_IN_KLON(oo : Owner, m : Klon)
  requires AllReady(flatten(oo))
  requires klonCalid(m)
  requires m.m.Keys >= (oo)
   ensures m.m.Keys >= flatten(oo)
{}



lemma FLATTEN_FLAT(oo : Owner)
  requires AllReady(flatten(oo))
   ensures forall a <- oo :: flatten(oo) >= flatten({a})
{}




lemma REACHING_KNUT0(a : Object, b : Object, pivot : Object)
  requires a.Ready()
  requires b.Ready()
  requires pivot.Ready()
  requires b in a.owner
  requires strictlyInside(b,pivot)

   ensures strictlyInside(a,b)
   ensures strictlyInside(a,pivot)
{
  assert a in collectObjectOwnerReaching(a,pivot);
//  assert forall o <- a.owner | not(outside(o,pivot) || (o == pivot)) :: o in collectOwnerReaching(a.owner,pivot);
}

lemma REACHING_KNUT1(a : Object, pivot : Object)
  requires a.Ready()
  requires pivot.Ready()
  requires strictlyInside(a,pivot)

   ensures a in collectObjectOwnerReaching(a,pivot)
   ensures forall o <- a.owner | strictlyInside(o,pivot) ::
     o in collectObjectOwnerReaching(o,pivot)
   ensures forall o <- a.owner | strictlyInside(o,pivot) ::
     o in collectObjectOwnerReaching(a,pivot)
{}


lemma REACHING_KNUT2(oo : Owner, o : Object, co : Owner, c : Object, m : Klon)
  requires AllReady(flatten(oo))
  requires o.Ready()
  requires AllReady(flatten(co))
  requires c.Ready()
  requires klonCalid(m)
  requires m.m.Keys >= (oo)
  requires o in m.m.Keys
   ensures m.m.Keys >= flatten(oo)

  requires co == mapThruKlon(oo,m)
  requires strictlyInside(o, m.o)   //TOO STRONG
  requires c == m.m[o]
   ensures strictlyInside(c, m.c)   //TOO STRONG


  requires recObjectReachingOwner(oo, o, oo, m.o)
   ensures recObjectReachingOwner(co, c, co, m.c) //ERR
{

//recObjectReachingOwner(co, c, co, m.c)

assert exists voo <- oo :: inside(voo,o) && recObjectReachingObject(voo, o, oo, m.o);
var voo :| (voo in oo)  && inside(voo,o) && recObjectReachingObject(voo, o, oo, m.o);
assert  recObjectReachingObject(voo, o, oo, m.o);

// assert flatten(co) >= flatten({c});

FLATTEN_FLAT(co);
assert forall a <- co :: flatten(co) >= flatten({a});

assert co == mapThruKlon(oo,m);
assert c == m.m[o];
var vco := m.m[voo];
assert voo in oo;
assert inside(voo,o);
assert vco in co;

REACHING_KNUT3(oo,voo,co,vco,m);

assert inside(vco,c); //ERR
assert recObjectReachingObject(vco, c, co, m.c); //ERR

assert exists a <- co :: inside(a,c) && recObjectReachingObject(a, c, co, m.c);

// Inside recObjectReachingOwner(co, c, co, m.c)
// Could not prove: exists a <- co :: inside(a,c)
///    && recObjectReachingObject(a, b, orig, pivot)

}

//NEW LEMMA IDEA - b in collectObjectOwnerReaching(a,pivot) vs frokmparthtowholewithouttheTroll(a,b,pivot)






lemma REACHING_KNUT3(oo : Owner, voo : Object, co : Owner, vco : Object, m : Klon)
   //FUCK THIS - am i just recreatiung KNUT2??
  requires AllReady(flatten(oo))
  requires voo.Ready()
  requires AllReady(flatten(co))
  requires vco.Ready()
  requires klonCalid(m)
  requires m.m.Keys >= (oo)
  requires voo in m.m.Keys
   ensures m.m.Keys >= flatten(oo)

  requires co == mapThruKlon(oo,m)
  requires inside(voo, m.o)   //TOO STRONG
  requires vco == m.m[voo]
   ensures inside(vco, m.c)   //TOO STRONG
{}



lemma REACHING_KNUT4(oo : Owner, voo : Object, co : Owner, vco : Object, m : Klon)
   //FUCK THIS - am i just recreatiung KNUT2??
  requires AllReady(flatten(oo))
  requires voo.Ready()
  requires AllReady(flatten(co))
  requires vco.Ready()
  requires klonCalid(m)
  requires m.m.Keys >= (oo)
  requires voo in m.m.Keys
   ensures m.m.Keys >= flatten(oo)

  requires co == mapThruKlon(oo,m)
  requires inside(voo, m.o)   //TOO STRONG
  requires vco == m.m[voo]
   ensures inside(vco, m.c)   //TOO STRONG
{}




lemma REACHING_OK(b' : Object, b : Object,  m : Klon)
  requires klonCalid(m)
  requires forall k <- m.m.Keys :: klonLine(k,m.m[k],m)
  requires b' in m.m.Keys
  requires b == m.m[b']
  requires strictlyInside(b',m.o)  //do I need this?  how much?   just in cases...
   ensures strictlyInside(b ,m.c)
   ensures klonLine(b',b,m)
   ensures b.owner == mapThruKlon(b'.owner,m)
   ensures b.bound == mapThruKlon(b'.bound,m)
   ensures forall a' <- m.m.Keys :: klonLine(a',m.m[a'], m)
   ensures forall a' <- m.m.Keys | strictlyInside(a',m.o) :: strictlyInside(m.m[a'], m.c)
  // ensures forall a' <- m.m.Keys, o' <- collectObjectOwnerReaching(a',m.o) :: inside(a',o')
  // ensures forall a' <- m.m.Keys, o' <- collectObjectOwnerReaching(a',m.o) :: inside(m.m[a'], m.m[o'])
  // ensures forall a' <- m.m.Keys                  | strictlyInside(a',m.o) :: (m.m[a'].owner == mapThruKlon(a'.owner,m))
  // ensures forall a' <- m.m.Keys, o' <- a'.owner  | strictlyInside(o',m.o) :: (m.m[o'] in m.m[a'].owner)
{
    forall a' <- m.m.Keys, o' <- a'.owner | strictlyInside(o',m.o)
      ensures (var o := m.m[o']; strictlyInside(o,m.c))
         {}

  forall a' <- m.m.Keys, o' <- a'.owner | strictlyInside(o',m.o)
      ensures (var o := m.m[o']; strictlyInside(o,m.c))
         {
            assert o' in collectObjectOwnerReaching(a',m.o) by {
              REACHING_KNUT0(a',o',m.o);
              assert strictlyInside(o',m.o);
              assert strictlyInside(a',m.o);
              REACHING_KNUT1(a',m.o);
               assert a' in collectObjectOwnerReaching(a',m.o);
              // assert coltlectObjectOwnerReaching(a',m.o) >= collectOwnerReaching(a'.owner,m.o);
               assert o' in a'.owner;
              assert o' in collectObjectOwnerReaching(o',m.o);
              assert o' in collectObjectOwnerReaching(a',m.o);
            }

         }

  // ensures forall a' <- m.m.Keys, o' <- collectObjectOwnerReaching(a',m.o) :: inside(m.m[a'], m.m[o'])
  // ensures forall a' <- m.m.Keys                  | strictlyInside(a',m.o) :: (m.m[a'].owner == mapThruKlon(a'.owner,m))
  // ensures forall a' <- m.m.Keys, o' <- a'.owner  | strictlyInside(o',m.o) :: (m.m[o'] in m.m[a'].owner)

}
//NEED a leema to say e,g. o in Klon,  o <= pivot. all the reaching stuff is "OK" while mlon is valid
//ALSO
// for obejcts inside the pibot & n the s3hadopw of the oo (or perhaps for the lot)
// there/ds a pretyt close relationshop there between keys & values,  and ownerhsiop and blhj blajh b;lavj...
//

lemma CLONING_PRESERVES_OWNERSHIP(oo : Owner, ob : Owner, co : Owner, cb : Owner, m : Klon)
  //given flattenInFlatten(ob,oo), ensure flattenInFlatten(cb,co)

  requires AllReady(flatten(oo))
  requires AllReady(flatten(ob))
  requires AllReady(flatten(co))
  requires AllReady(flatten(cb))
  requires klonCalid(m)
  requires m.m.Keys >= flatten(oo)
  requires m.m.Keys >= flatten(ob)
  requires m.m.Values >= flatten(cb)

  requires recOwnerReaching(oo,ob,m.o)

  requires co == mapThruKlon(oo,m)
  requires cb == mapThruKlon(ob,m)

   ensures recOwnerReaching(co,cb,m.c)
{
  assert m.m.Keys   >= flatten(ob);
  assert m.m.Values >= flatten(cb);

  forall b' : Object <- collectOwnerReaching(ob,m.o)
    ensures recObjectReachingOwner(co,m.m[b'],co,m.c)
      {
        var b := m.m[b'];

        assert recObjectReachingOwner(oo, b', oo, m.o);

        RORO(oo,b',oo, co,b,co, m);
//exists a <- aa :: inside(a,b) && recObjectReachingObject(a, b, orig, pivot)
        assert recObjectReachingOwner(co, b,  co, m.c); //ERR
      }

assert forall b <- collectOwnerReaching(cb,m.c) :: recObjectReachingOwner(co,b,co,m.c);  //ERR

assert recOwnerReaching(co,cb,m.c);
}

lemma CLONING_PRESERVES_IDENTITY(k : Object, v : Object, m : Klon)
  requires k.Ready()
  requires v.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(k)
  requires v == m.m[k]
  requires klonLine(k,v,m)
  requires strictlyInside(k,m.o)

   ensures klonIdentity(k,v,m)
   ensures strictlyInside(v,m.c)
   ensures v.owner == mapThruKlon(k.owner,m)
   ensures v.bound == mapThruKlon(k.bound,m)
{
    assert strictlyInside(k,m.o);
    assert k != v;
    assert k != m.o;
    assert v.owner == mapThruKlon(k.owner,m);
    assert v.bound == mapThruKlon(k.bound,m);
}

lemma CLONING_PRESERVES_INSIDE_6II(k : Object, v : Object, l : Object, w : Object, m : Klon)
  requires k.Ready()
  requires v.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(k)
  requires v == m.m[k]
  requires klonLine(k,v,m)
  requires strictlyInside(k,m.o)

   ensures strictlyInside(v,m.c)
   ensures v.owner == mapThruKlon(k.owner,m)
   ensures v.bound == mapThruKlon(k.bound,m)

  requires l.Ready()
  requires w.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(l)
  requires w == m.m[l]
  requires klonLine(l,w,m)
  requires strictlyInside(l,m.o)

  requires inside(k,l)
//  requires strictlyInside(k,l)

   ensures strictlyInside(w,m.c)
   ensures w.owner == mapThruKlon(l.owner,m)
   ensures w.bound == mapThruKlon(l.bound,m)

   ensures inside(v,w)
//   ensures strictlyInside(v,w)
  {
    KLON_IDENTITY(k,v,m);
//    CLONING_PRESERVES_IDENTITY(k,v,m);
    assert strictlyInside(k,m.o);
    assert v.owner == mapThruKlon(k.owner,m);
    assert v.bound == mapThruKlon(k.bound,m);

    KLON_IDENTITY(l,w,m);
//    CLONING_PRESERVES_IDENTITY(l,w,m);
    assert strictlyInside(l,m.o);
    assert w.owner == mapThruKlon(l.owner,m);
    assert w.bound == mapThruKlon(l.bound,m);

    assert inside(k,l);
    assert fromPartToWholeWithoutTheTroll(k,l,m.o);
    assert fromPartToWholeWithoutTheTroll(v,w,m.o);
    assert inside(v,w);
  }




lemma RORO(oo : Owner, o : Object, ooo : Owner,
           co : Owner, c : Object, oco : Owner, m : Klon)

  requires AllReady(flatten(oo))
  requires o.Ready()
  requires AllReady(flatten(ooo))
  requires m.o.Ready()

  requires flatten(ooo) >= flatten(oo)
   ensures forall a <- oo :: flatten(ooo) >= flatten({a})
   ensures exists a <- oo :: inside(a,o)
   ensures (o in collectOwnerReaching(oo,m.o))

  requires AllReady(flatten(co))
  requires c.Ready()
  requires AllReady(flatten(oco))
  requires m.c.Ready()

  requires flatten(oco) >= flatten(co)
   ensures forall a <- co :: flatten(oco) >= flatten({a})
   ensures exists a <- co :: inside(a,c)
   ensures (c in collectOwnerReaching(co,m.c))


  requires klonCalid(m)

  requires m.m.Keys >= oo > {}
  requires co == mapThruKlon(oo,m)

  requires recObjectReachingOwner(oo, o, ooo, m.o)
   ensures recObjectReachingOwner(co, c, oco, m.c)
{
  assert recObjectReachingOwner(oo, o, ooo, m.o);

assert exists a <- oo :: inside(a,o) && strictlyInside(a,m.o) && recObjectReachingObject(a, o, ooo, m.o);
var voo :| (voo in oo) && inside(voo,o) && strictlyInside(voo,m.o) && recObjectReachingObject(voo, o, ooo, m.o);

assert inside(voo,o);
assert (flatten(ooo) >= flatten({voo}));
assert recObjectReachingObject(voo, o, ooo, m.o);

var vco := m.m[voo];

CLONING_PRESERVES_INSIDE(voo,vco, o,c, m);

assert inside(vco,c);
assert (flatten(oco) >= flatten({vco}));
assert recObjectReachingObject(vco, c, oco, m.c);

assert flatten(oco) >= flatten(co);

assert exists a <- co ::
    && true
         && inside(a,c)
         && (flatten(oco) >= flatten({a}))
         && recObjectReachingObject(a, c, oco, m.c)
          ;

  assert recObjectReachingOwner(co, c, oco, m.c);
}

/////////////////////////////////////////////////////////////////////////////////////////////////////////////

predicate moreElementsReaching(aa : Owner, bb : Owner, pivot : Object)
 // pointwise - aa's collectOwnerReaching (ie. flattenReaching) is a superset eq to bb's
  requires forall a <- aa :: a.Ready()
  requires forall b <- bb :: b.Ready()
  requires pivot.Ready()
    { forall b <- collectOwnerReaching(bb,pivot) :: b in collectOwnerReaching(aa,pivot) }

predicate supersetReaching(aa : Owner, bb : Owner, pivot : Object)
 // setwise - aa's collectOwnerReaching (ie. flattenReaching) is a superset eq to bb's
  requires forall a <- aa :: a.Ready()
  requires forall b <- bb :: b.Ready()
  requires pivot.Ready()
    { collectOwnerReaching(aa,pivot) >= collectOwnerReaching(bb,pivot) }

lemma OWNER_REACHING0(aa : Owner, bb : Owner, pivot : Object)
  requires forall a <- aa :: a.Ready()
  requires forall b <- bb :: b.Ready()
  requires pivot.Ready()
   ensures moreElementsReaching(aa,bb,pivot) <==> supersetReaching(aa,bb,pivot)

 //  ensures recOwnerReaching(aa,bb,pivot) <==> moreElementsReaching(aa,bb,pivot)
 //  ensures recOwnerReaching(aa,bb,pivot) <==> supersetReaching(aa,bb,pivot)
    {}

lemma OWNER_REACHING1(aa : Owner, bb : Owner, pivot : Object)
  requires forall a <- aa :: a.Ready()
  requires forall b <- bb :: b.Ready()
  requires pivot.Ready()
   ensures recOwnerReaching(aa,bb,pivot)  ==> moreElementsReaching(aa,bb,pivot)
   ensures recOwnerReaching(aa,bb,pivot) <==  moreElementsReaching(aa,bb,pivot)
   ensures recOwnerReaching(aa,bb,pivot) <==> moreElementsReaching(aa,bb,pivot)
    {}


lemma OWNER_REACHING2(aa : Owner, bb : Owner, pivot : Object)
  requires forall a <- aa :: a.Ready()
  requires forall b <- bb :: b.Ready()
  requires pivot.Ready()
   ensures recOwnerReaching(aa,bb,pivot)  ==> supersetReaching(aa,bb,pivot)
   ensures recOwnerReaching(aa,bb,pivot) <==  supersetReaching(aa,bb,pivot)
   ensures recOwnerReaching(aa,bb,pivot) <==> supersetReaching(aa,bb,pivot)
    {}

lemma OWNER_REACHING3(aa : Owner, bb : Owner, pivot : Object)
  requires forall a <- aa :: a.Ready()
  requires forall b <- bb :: b.Ready()
  requires pivot.Ready()
   ensures recOwnerReaching(aa,bb,pivot)  ==> moreFlattenThanMandelsong(aa,bb,pivot)
   ensures recOwnerReaching(aa,bb,pivot) <==  moreFlattenThanMandelsong(aa,bb,pivot)
   ensures recOwnerReaching(aa,bb,pivot) <==> moreFlattenThanMandelsong(aa,bb,pivot)
    {}


lemma OWNER_REACHING4(aa : Owner, bb : Owner, pivot : Object)
  requires forall a <- aa :: a.Ready()
  requires forall b <- bb :: b.Ready()
  requires pivot.Ready()
   ensures moreElementsReaching(aa,bb,pivot)  ==> moreFlattenThanMandelsong(aa,bb,pivot)
   ensures moreElementsReaching(aa,bb,pivot) <==  moreFlattenThanMandelsong(aa,bb,pivot)
   ensures moreElementsReaching(aa,bb,pivot) <==> moreFlattenThanMandelsong(aa,bb,pivot)
    {}

lemma OWNER_REACHING7(aa : Owner, bb : Owner, pivot : Object)
  requires forall a <- aa :: a.Ready()
  requires forall b <- bb :: b.Ready()
  requires pivot.Ready()
   ensures flatten(aa) >= collectOwnerReaching(aa,pivot)
   ensures flatten(bb) >= collectOwnerReaching(bb,pivot)
    {}

lemma OWNER_REACHING8(aa : Owner, bb : Owner, pivot : Object)
  requires forall a <- aa :: a.Ready()
  requires forall b <- bb :: b.Ready()
  requires pivot.Ready()
  requires flatten(aa) >= flatten(bb)
    {
      assert forall b <- flatten(bb) :: b in flatten(aa);
      assert forall b <- collectOwnerReaching(bb,pivot) :: b in flatten(aa);
    }

lemma OWNER_REACHING9(aa : Owner, bb : Owner, pivot : Object)
  requires forall a <- aa :: a.Ready()
  requires forall b <- bb :: b.Ready()
  requires pivot.Ready()
  requires moreElementsReaching(aa,bb,pivot)
    {
      assert forall b <- flatten(bb) :: b in flatten(aa);
      assert forall b <- collectOwnerReaching(bb,pivot) :: b in flatten(aa);
    }

predicate moreFlattenThanMandelsong(aa : Owner, bb : Owner, pivot : Object)
  requires forall a <- aa :: a.Ready()
  requires forall b <- bb :: b.Ready()
  requires pivot.Ready()
    { forall b <- collectOwnerReaching(bb,pivot) :: exists a <- aa :: inside(a,b) }


 /////////////////////////////////////////////////////////////////////////////////////////////////////////////
/////////////////////////////////////////////////////////////////////////////////////////////////////////////
function collectOwnerReaching(soup : Owner, pivot : Object) : (rv : set<Object>)
///gets all owners - inside & outsidem, including the pivot but excluding any owners reachable ONLY through the pivot.
   decreases allAMFOs(soup), 5
   requires forall o <- soup :: o.Ready()
    ensures forall r <- rv :: r in flatten(soup)
    ensures rv <= flatten(soup)
    ensures (pivot in flatten(soup)) <== (pivot in rv)
    { var rr :=  (set o <- soup, ooo <- collectObjectOwnerReaching(o,pivot) :: ooo)  ;
      rr}

function collectObjectOwnerReaching(o : Object, pivot : Object) : (rv : set<Object>)
///gets all owners - inside & outsidem, including the pivot but excluding any owners reachable ONLY through the pivot.
  decreases o.AMFO, 1
   requires o.Ready()
    ensures forall r <- rv :: r in o.AMFO
    ensures o.AMFO >= rv
    ensures forall r <- rv :: inside(o,r)
    ensures (o == pivot) ==> (rv == {pivot})
    ensures (pivot in o.AMFO) <== (pivot in rv)
    ensures outside(o,pivot) ==> (rv == o.AMFO)
    { if (outside(o,pivot)) then (o.AMFO)
        else if (o == pivot) then ({pivot})
          else ({o}+collectOwnerReaching(o.owner,pivot)) }

/////////////////////////////////////////////////////////////////////////////////////////////////////////////
/////////////////////////////////////////////////////////////////////////////////////////////////////////////


lemma COLLECT_REACHING0(aa : Owner, b : Object, pivot : Object)
  requires forall a <- aa :: a.Ready()
  requires b.Ready()
  requires b in collectOwnerReaching(aa, pivot)
   ensures exists a <- aa :: inside(a,b)
     {}

lemma COLLECT_REACHING1(b : Object, pivot : Object)
  requires b.Ready()
  //requires b in collectOwnerReaching(aa, pivot)
  requires b != pivot
   ensures collectObjectOwnerReaching(b, pivot) >= collectOwnerReaching(b.owner, pivot)
     {
       if (outside(b,pivot))
           { assert b.AMFO >= collectOwnerReaching(b.owner, pivot);
             assert collectObjectOwnerReaching(b, pivot) >= collectOwnerReaching(b.owner, pivot);
            return; }

       if (b == pivot)
            { assert false; return; }

       assert inside(b,pivot);
       assert ({b}+collectOwnerReaching(b.owner,pivot)) >= collectOwnerReaching(b.owner,pivot);

     }


//
// lemma COLLECT_REACHING2(a : Object, b : Object, orig : Owner, pivot : Object)
//   requires a.Ready()
//   requires b.Ready()
//   requires AllReady(flatten(orig))
//   requires pivot.Ready()
//   requires collectOwnerReaching(orig,pivot) >= collectOwnerReaching({a}, pivot)
//   requires a != pivot
//
//   requires pivot.Ready()
//   requires a in collectOwnerReaching(orig,pivot)
//    ensures collectOwnerReaching(orig,pivot) >= collectOwnerReaching(a.owner,pivot)
//      {
// //        if (outside(b,pivot))
// //            { assert b.AMFO >= collectOwnerReaching(b.owner, pivot);
// //              assert collectObjectOwnerReaching(b, pivot) >= collectOwnerReaching(b.owner, pivot);
// //             return; }
// //
// //        if (b == pivot)
// //             { assert false; return; }
// //
// //        assert inside(b,pivot);
// //        assert ({b}+collectOwnerReaching(b.owner,pivot)) >= collectOwnerReaching(b.owner,pivot);
//
//      }
//



































































































//
//
//
//
// predicate hazelburn(oa : Owner, ob : Owner, pivot : Object) : (rv : bool)
//  decreases flatten(oa)
//  //recursive version of flatten(oa) >= flatten(ob)
//   requires AllReady(flatten(oa))
//   requires AllReady(flatten(ob))
//   requires pivot.Ready()
//    ensures rv <==> ( campbelltown(oa,ob,pivot))
//    ensures rv <==> (forall b <- flatten(ob) :: b in flatten(oa))
//    ensures rv <==> (flatten(oa) >= flatten(ob))
//    ensures rv <==> (interior(oa,ob))
//    { longrow4(oa, ob, oa, pivot) }
//
// predicate longrow4(oa : Owner, ob : Owner, og : Owner, pivot : Object) : (rv : bool)
//  decreases flatten(oa), 400gaz
//  //recursive version of flatten(oa) >= flatten(ob)
//   requires AllReady(flatten(oa))
//   requires AllReady(flatten(ob))
//   requires AllReady(flatten(og))
//   requires pivot.Ready()
//   requires flatten(oa) <= flatten(og)
//    ensures rv  ==> (campbelltown(og,ob,pivot))
//    ensures rv <==> (campbelltown(oa,ob,pivot))
//    ensures rv <==> (forall b <- collectOwnerReaching(ob, pivot) :: b in collectOwnerReaching(oa, pivot))
//    ensures rv  ==> (forall b <- collectOwnerReaching(ob, pivot) :: b in collectOwnerReaching(og, pivot))
// //     { forall b <- flatten(ob) :: longrow3(oa,b,og,pivot) }
//      { forall b <- collectOwnerReaching(ob,pivot) :: longrow3(oa,b,og,pivot) }
//v
//
// predicate longrow(a : Object, b : Object, og : Owner, pivot : Object) : (rv : bool)
//  decreases a.AMFO, 50
//  //recursive version of b in flatten(oa) &&  a in flatten(oa5) && insiade(a,b)3
//   requires a.Ready()
//   requires b.Ready()
//   requires AllReady(flatten(og))
//   requires pivot.Ready()
//   requires a in collectOwnerReaching(og,pivot)
//   requires b in collectOwnerReaching(og,pivot)
//   ensures rv  ==> a in collectOwnerReaching(og,pivot) && (b in collectOwnerReaching(og,pivot)) && (inside(a,b))
//   ensures rv  ==> (b in collectOwnerReaching(og,pivot))
//   ensures rv ==> inside(a,b)
//     { || (a==b)
//       || longrow3(a.owner * collectOwnerReaching(og,pivot),b,og,pivot)
//     }    //WRONG THING BUT MIGHT WORK
//           //IF WE"RE THE PIVKT WE HSOULD GIVE UP, RIGHRT?
//
//
// lemma HAZELBURN(oo : Owner, ob : Owner, co : Owner, cb : Owner, m : Klon)
//   //given flattenInFlatten(ob,oo), ensure flattenInFlatten(cb,co)
//
//   requires AllReady(flatten(oo))
//   requires AllReady(flatten(ob))
//   requires AllReady(flatten(co))
//   requires AllReady(flatten(cb))
//   requires klonCalid(m)
//   requires m.m.Keys >= flatten(oo)
//   requires m.m.Keys >= flatten(ob)
//   requires m.m.Values >= flatten(cb)
//
//   // requires flatten(oo) >= flatten(ob)
//   //  ensures interior(oo,ob)
//   requires hazelburn(oo,ob,m.o)
//
// //  requires springbank(oo,ob)
//
//   requires co == mapThruKlon(oo,m)
//   requires cb == mapThruKlon(ob,m)
//
// //  ensures springbank(co,cb)
//
//    ensures hazelburn(co,cb,m.c)
// //   ensures flatten(co) >= flatten(cb)
// //   ensures interior(co,cb)
// {
//   assert m.m.Keys   >= flatten(ob);
//   assert m.m.Values >= flatten(cb);
//
//   // forall b' <- flatten(oo) ensures (var b := m.m[b']; longrow3(co,b,co,m.c))
// //  forall b <- flatten(cb) ensures (longrow3(co,b,co,m.c))
//    {
// ///    assert longrow3(co,b,co,m.c);
//    }
//
//
// forall b' <- collectOwnerReaching(oo,m.o)
//    ensures (var b := m.m[b']; longrow3(co,b,co,m.c))
//    {
//     var b := m.m[b'];
//     assert exists a <- oo :: inside(a,b) && longrow(a, b, co, m.c);
//     assert longrow3(co,b,co,m.c);
//    }
//
//
//       // assert exists b' <- flatten(oo)  :: m.m[b'] == b;
// /// ear fropsps off>
// //
// // THERE_IS_A_SEED(oo,b');
// // assert exists o : Object <- oo :: inside(o,b');
// // var o :| (o in oo) && inside(o,b');
// //
// // assert o in oo;
// // assert co == mapThruKlon(oo,m);
// //
// // assert m.m[o] in co;
// //
// // var b := m.m[b'];
// // var a := m.m[o];
// // assert a in co;
// //
// // assert inside(o,b');
// // //assert b in flatten(co);
// //
// // // assert inside(a,b);
// // THERE_IS_A_SEED(co,b);
// // assert exists a : Object <- co :: inside(a,b);
//
//    }
//
//
//
//
//
// lemma HZB(oo : Owner, ob : Owner, co : Owner, cb : Owner, m : Klon)
//   //given flattenInFlatten(ob,oo), ensure flattenInFlatten(cb,co)
//
//   requires AllReady(flatten(oo))
//   requires AllReady(flatten(ob))
//   requires AllReady(flatten(co))
//   requires AllReady(flatten(cb))
//   requires klonCalid(m)
//   requires m.m.Keys >= flatten(oo)
//   requires m.m.Keys >= flatten(ob)
//   requires m.m.Values >= flatten(cb)
//
//   requires hazelburn(oo,ob,m.o)
//
//   requires co == mapThruKlon(oo, m)
//   requires cb == mapThruKlon(ob, m)
//
//   ensures hazelburn(co,cb,m.c)
// //////  ensures flatten(co) >= flatten(cb)
// {
//   assert m.m.Keys   >= flatten(ob);
//   assert m.m.Values >= flatten(cb);
//
//   forall b' <- flatten(oo) ensures (var b := m.m[b']; longrow3(co,b,co,m.c))
// //  forall b <- flatten(cb) ensures (longrow3(co,b,co,m.c))
//    {
//       // assert exists b' <- flatten(oo)  :: m.m[b'] == b;i
// var b :=  m.m[b'];
// /// ear fropsps off>
// //assert isFlat(oo) is CLEAY WRONG
// //assert isFlat(flatten(oo) isa veyr different  matter!
//
//    assert longrow3(oo,b',oo,m.o);
//
// //CANNOT PROVE THE FOLLOWIUNG.  WHY?????
//  // assume exists a : Object <- co :: inside(a,b) && longrow(a, b, co, m.c);
//
// if (b in collectOwnerReaching(co,m.c))
// {
//    assert exists a : Object <- co :: inside(a,b) && longrow(a, b, co, m.c);
//
// assert b in flatten(co);
// var y := SEED(co,b);
// assert inside(y,b);
//
// }
// else
// {
//    // assume exists a : Object <- co :: inside(a,b) && longrow(a, b, co, m.c);
// }
//
//
//    }//forall
//
// }//HZB
//
//
//
//
//
//
//
//
//
//
// lemma flatInside(oo : Owner, b : Object)
//   requires forall o <- oo :: o.Ready()
//   requires b.Ready()
//   requires b in flatten(oo)
//    ensures exists a : Object <- oo :: inside(a,b)
//      {}
//
// ghost function SEED(oo : Owner, b : Object) : (a : Object)
//   requires forall o <- oo :: o.Ready()
//   requires b.Ready()
//   requires b in flatten(oo)
// //  requires exists a <- oo :: inside(a,b)
//    ensures (a in oo) && inside(a,b)
//    {
//     flatInside(oo,b);
//       assert exists a <- oo :: inside(a,b);
//       var a :| (a in oo) && inside(a,b);
//       a
//      }
//
// lemma THERE_IS_A_SEED(oo : Owner, b : Object)
//   requires forall o <- flatten(oo) :: o.Ready()
//   requires b.Ready()
//   requires b in flatten(oo)
//    ensures exists a <- oo :: inside(a,b)
//    {}
//
// lemma THERE_IS_A_MAP(oo : Owner, m : Klon)
//
// {}
//
// lemma SOPHIA(oo : Owner, ob : Owner, co : Owner, cb : Owner, m : Klon)
//   requires ROO: AllReady(flatten(oo))
//   requires ROB: AllReady(flatten(ob))
// //   requires RCO: AllReady(flatten(co))
// //   requires RCB: AllReady(flatten(cb))
// //   requires KCM: klonCalid(m)
// //   requires KOO: m.m.Keys >= flatten(oo)
// //   requires KOB: m.m.Keys >= flatten(ob)
// //   requires VCB: m.m.Values >= flatten(cb)
// //
// //   requires HZB: hazelburn(oo,ob,m.o)
// //
// //   requires MCO: co == mapThruKlon(oo, m)
// //   requires MCB: cb == mapThruKlon(ob, m)
// {
//    assert (forall bb <- flatten(oo) :: exists b <- oo :: inside(b,bb)) by { reveal ROO; forall bb <- flatten(oo) { THERE_IS_A_SEED(oo,bb); }}
// //
// //   assert  forall b' <- flatten(oo) :: exists o : Object <- oo :: inside(o,b') by { reveal ROO; }
//
//   assert (forall bb <- flatten(ob) :: exists b <- ob :: inside(b,bb)) by { reveal ROB; forall bb <- flatten(ob) { THERE_IS_A_SEED(ob,bb); }}
//
//
// //   assert forall bb <- flatten(oo) :: exists a <- oo, aa <- a.AMFO :: aa == bb by { reveal ROO; }
// //
// //   assert forall b : Object <- flatten(oo) :: exists a : Object <- oo :: (b in a.AMFO)by { reveal ROO; }
// }
//
//
//
// lemma SOPHIA_BROKEN(oo : Owner, ob : Owner, co : Owner, cb : Owner, m : Klon)
//   requires AllReady(flatten(oo))
//   requires AllReady(flatten(ob))
//   requires AllReady(flatten(co))
//   requires AllReady(flatten(cb))
//   requires klonCalid(m)
//   requires m.m.Keys >= flatten(oo)
//   requires m.m.Keys >= flatten(ob)
//   requires m.m.Values >= flatten(cb)
//
//   requires interior(oo,ob)
//   requires hazelburn(oo,ob,m.o)
//   requires co == mapThruKlon(oo, m)
//   requires cb == mapThruKlon(ob, m)
// {
//   forall b' <- flatten(oo) { b'.ExtraReady(); }
//
//   assert (forall bb <- flatten(oo) :: exists b <- oo :: inside(b,bb));
//
//   assert  forall b' <- flatten(oo) :: exists o : Object <- oo :: inside(o,b');
//
//   assert (forall bb <- flatten(ob) :: exists b <- ob :: inside(b,bb));
//
//
//   assert forall b <- ob, bb <- b.AMFO :: exists a <- oo, aa <- a.AMFO :: aa == bb;
//
//   assert forall bb <- flatten(oo) :: exists a <- oo, aa <- a.AMFO :: aa == bb;
//
//   assert forall b : Object <- flatten(oo) :: exists a : Object <- oo :: (b in a.AMFO);
//
// }
//
//
// predicate interior(aa : Owner, bb : Owner) {flatten(aa) >= flatten(bb)}
//
// predicate springbank(oa : Owner, ob : Owner) : (rv : bool)
//  //AMNFO based version of flatten(oa) >= flatten(ob)
//   requires AllReady(flatten(oa))
//   requires AllReady(flatten(ob))
//       {forall b <- ob, bb <- b.AMFO :: exists a <- oa, aa <- a.AMFO :: aa == bb}
//
// predicate campbelltown(oa : Owner, ob : Owner, pivot : Object) : (rv : bool)
//   requires AllReady(flatten(oa))
//   requires AllReady(flatten(ob))
// //      {collectOwnerReaching(oa,pivot) >= collectOwnerReaching(ob,pivot)}
// {forall bb <- collectOwnerReaching(ob,pivot) :: bb in collectOwnerReaching(oa,pivot)}
//
// lemma SPRINGBANK0(oa : Owner, ob : Owner)
//   requires AllReady(flatten(oa))
//   requires AllReady(flatten(ob))
//   requires forall b <- ob, bb <- b.AMFO :: exists a <- oa, aa <- a.AMFO :: aa == bb
//    ensures flatten(oa) >= flatten(ob)
// {}
//
// lemma SPRINGBANK1(oa : Owner, ob : Owner)
//   requires AllReady(flatten(oa))
//   requires AllReady(flatten(ob))
//   requires flatten(oa) >= flatten(ob)
//    ensures forall b <- ob, bb <- b.AMFO :: exists a <- oa, aa <- a.AMFO :: aa == bb
// {}
//
// lemma SPRINGBANK2(oa : Owner, ob : Owner)
//   requires AllReady(flatten(oa))
//   requires AllReady(flatten(ob))
//   requires springbank(oa,ob)
//    ensures flatten(oa) >= flatten(ob)
// {}
//
// lemma SPRINGBANK3(oa : Owner, ob : Owner)
//   requires AllReady(flatten(oa))
//   requires AllReady(flatten(ob))
//   requires flatten(oa) >= flatten(ob)
//    ensures springbank(oa,ob)
// {}
//
// lemma SPRINGBANK4(oa : Owner, ob : Owner)
//   requires AllReady(flatten(oa))
//   requires AllReady(flatten(ob))
//   requires springbank(oa,ob)
//    ensures forall b <- ob, bb <- b.AMFO :: exists a <- oa, aa <- a.AMFO :: aa == bb
// {}
//
// lemma SPRINGBANK5(oa : Owner, ob : Owner)
//   requires AllReady(flatten(oa))
//   requires AllReady(flatten(ob))
//   requires forall b <- ob, bb <- b.AMFO :: exists a <- oa, aa <- a.AMFO :: aa == bb
//    ensures springbank(oa,ob)
// {}
//
//
// lemma SPRINGBANK7 (ob : Owner)
//   requires AllReady(flatten(ob))
// {
//  assert (forall bb <- flatten(ob) :: exists b <- ob :: inside(b,bb));
// }
//
// lemma SPRINGBANK8 (a : Object, z : Object, ob : Owner)
//   requires a.Ready()
//   requires z.Ready()
//   requires AllReady(flatten(ob))
//    ensures forall oo <- flatten({a}) :: inside(a,oo)
//    ensures (forall bb <- flatten(ob) :: bb in flatten(ob))
//    ensures (forall bb <- flatten(ob) :: exists b <- ob :: bb in b.AMFO)
//    ensures (forall bb <- flatten(ob) :: exists b <- ob :: inside(b,bb))
// {
//  // forall bb <- flatten(ob)  { FLATAMFO(bb); }
//  assert (forall bb <- flatten(ob) :: exists b <- ob :: inside(b,bb));
// }
//
// lemma SPRINGBANK9(oa : Owner, ob : Owner)
//   requires AllReady(flatten(oa))
//   requires AllReady(flatten(ob))
//    ensures (forall bb <- flatten(ob) :: bb in flatten(oa)) <==> springbank(oa,ob)
// {}
//
//
// //////////////////////
//
// /////////////////////////
//
//
//
//
//
//
// ///////////////////////////////////////////////////////////////////////////////////////////////////////////
//
// lemma {:verify false}  GLENMORE(oo : Owner, ob : Owner, co : Owner, cb : Owner, m : Klon)
//   //given flattenInFlatten(ob,oo), ensure flattenInFlatten(cb,co)
//
//   requires AllReady(flatten(oo))
//   requires AllReady(flatten(ob))
//   requires AllReady(flatten(co))
//   requires AllReady(flatten(cb))
//   requires klonCalid(m)
//   requires m.m.Keys >= oo
//   requires m.m.Keys >= ob
//
//   requires co == mapThruKlon(oo, m)
//   requires cb == mapThruKlon(ob, m)
//
//   //  requires forall o <- ob :: outside(o,m.o)  //OPTION bound can't be INSIDE the main clone??
//
//   requires flatten(oo) >= flatten(ob)
//
//   ensures flattenInFlatten(ob,oo)
//
//   ensures flattenInFlatten(cb,co)
//   ensures flatten(co) >= flatten(cb)
// {
//   assert flatten(oo) >= flatten(ob);
//
//   forall k <- ob ensures (objectInFlatten(k,oo) && objectInFlatten(m.m[k],co))
//   {
//     assert objectInFlatten(k,oo);
//     assert co == mapThruKlon(oo, m);
//     var v := m.m[k];
//     assert v in cb by { assert cb == mapThruKlon(ob,m); }
//     assert v in flatten(cb);
//
//     if (k in oo) { //we're done this k
//       assert v in co;
//       assert objectInFlatten(v,co);
//     } else {
//
//       assert k !in oo;
//       assert exists o <- oo :: objectInFlatten(k,o.owner);
//       var o :| (o in oo) && objectInFlatten(k,o.owner);
//       assert m.objectInKlon(o);
//
//       assert o in flatten(oo);
//       assert k in flatten(o.owner);
//       BUNKY(k,o.owner);
//       assert o.AMFO > o.AMFX == flatten(o.owner);
//       assert k in o.AMFO;
//
//       var c := m.m[o];
//       assert k != o;
//       assert k in flatten(o.owner);
//       assert k in o.AMFO;
//       // assert v in flatten(c.owner);
//       // assert v in c.AMFO;
//       assert v != c;
//
//       assert k in flatten(ob);
//       assert v in flatten(cb);
//       // assert c in flatten(cb);
//       assert o in flatten(oo);
//       assert c in flatten(co);
//
//       BENMORE(k, v, o, c, oo, ob, co, cb, m);
//
//       assert v in flatten(co);
// //      assert v in c.AMFO;
//
//       assert objectInFlatten(v,co);
//       assert objectInFlatten(m.m[k],co);
//     } // end else (k != oo)
//   } //end forall k
//
//   assert flattenInFlatten(cb,co);
// }
//
//
// lemma FuckingFlatFuckingTown4(aa : Owner, bb : Owner)
//   requires AllReady(aa)
//   requires AllReady(bb)
//   requires bb == flatten(aa)
//    ensures isFlat(bb)
//    {
//     assert forall a <- aa :: a.Ready();
//     assert forall b <- bb :: b.Ready();
//
// forall o <- bb, oo <- o.AMFO ensures (oo in bb)
//   {
//     if (oo in aa) {assert (oo in bb);}
//     if (oo !in aa) {
//        assert exists a <- aa :: oo in a.AMFO;
//       }
//    }
// }
//
//
//
//
//
// lemma {:verify false} KVOCM(k : Object, v : Object, o : Object, c : Object, m : Klon)
//  //have broken this with the latest edits
//
//   //k - element of "bound" (flatten ob) that we are looking for
//   //v - element of clone bound v = m.m[k]
//   //o - element of "owner we are currently working up"
//   //c - corrresponding element of "clone bound - c == m.m[o]"
//   decreases o.AMFO
//
//   requires k.Ready()
//   requires v.Ready()
//   requires o.Ready()
//   requires c.Ready()
//
//   requires klonCalid(m)
//   requires klonIdentity(k,v,m)
//   requires m.objectInKlon(k)
//   requires m.objectInKlon(o)
//
//   requires v == m.m[k]
//   requires c == m.m[o]
//
//   requires klonLine(k,v,m)
//   requires klonLine(o,c,m)
//
//   requires inside(o,k)
//    ensures inside(c,v)
// //   ensures flatten()///who the FUCK KNOWA
//
// //   requires o in k.owner
// //     ensures objectInFlatten(o,k.owner)
// //     ensures strictlyInside(k,o)
//   {
// if (k == o) {
//   assert v == c;
//   assert o.AMFO == k.AMFO;
//   return;
//   }
//
//   if (k == m.o) {
//     assert (k != v);
//     assert k == m.o;
//     assert (v == m.c);
//     assert (v.owner == m.clowner);
//     assert (v.bound == m.clbound);
// ///////////////////////////////////////////////////
//     assert forall ooo <- k.owner :: outside(ooo,k);
//     assert forall ooo <- k.owner ::  inside(k,ooo);
//     assert strictlyInside(k,o);
//     assert outside(o,m.o);
//     assert m.m[o] == o == c;
//     assert outside(o,m.c);
//     assert o in k.owner; //NEW 15Dec2026
//     assert strictlyInside(k,o);
//     assert c in k.owner;
//     assert inside(c,v);
// ///////////////////////////////////////////////////
// // assert c in v.owner;
// // assert c in v.AMFO;
//   } else if (outside(k,m.o)) {
//     assert k != m.o;
//     assert m.m[k] == v == k;
//     assert (v.bound == k.bound);
//     assert (v.owner == k.owner);
//     assert o in k.owner;
//     assert forall ooo <- k.owner :: outside(ooo,k);
//     assert forall ooo <- k.owner :: inside(k,ooo);
//     assert strictlyInside(k,o);
//     assert outside(o,m.o);
//     assert m.m[o] == o == c;
//     assert outside(o,m.c);
// assert inside(c,v);
// assert c in v.owner;
//   } else {
//       assert not(outside(k, m.o));
//       assert not(not(inside(k,m.o)));
//       assert inside(k,m.o);
//
//       assert not(k == m.o);
//       STRICTLY_COME_INSIDE(k,m.o);
//       assert strictlyInside(k, m.o);
//       assert (k != v);
//       assert (v.bound == mapThruKlon(k.bound, m));
//       assert (v.owner == mapThruKlon(k.owner, m));
// assert c in v.owner;
//   }
// // assert c in v.owner;
//   }
//
//
// lemma {:verify false} BENMORE(k : Object,  v : Object, o : Object, c : Object, oo : Owner,  ob : Owner, co : Owner, cb : Owner, m : Klon)
//   //k - element of "bound" (flatten ob) that we are looking for
//   //v - element of clone bound v = m.m[k]
//   //o - element of "owner we are currently working up"
//   //c - corrresponding element of "clone bound - v = m.m[o]"
//   decreases o.AMFO
//
//   requires k.Ready()
//   requires v.Ready()
//   requires o.Ready()
//   requires c.Ready()
//
//   requires AllReady(flatten(oo))
//   requires AllReady(flatten(ob))
//   requires AllReady(flatten(co))
//   requires AllReady(flatten(cb))
//
//   requires klonCalid(m)
//   requires m.m.Keys >= oo
//   requires m.m.Keys >= ob
//
//   requires co == mapThruKlon(oo, m)
//   requires cb == mapThruKlon(ob, m)
//
//   requires flatten(oo) >= flatten(ob)
//   //  requires forall o <- ob :: outside(o,m.o)  //OPTION bound can't be INSIDE the main clone??
//
//   requires k != o
//   requires k in o.AMFO   //i,e  inside(o,k)     //or k in ,AMFX - strictlyInside(o,k)
//   //requires v in c.AMFO   //i.e. inside(c,v())   //***15Dec2026 New
//
//   requires k !in oo
//   requires k in flatten(ob) // thus flatten(oo)
// //  requires k in flatten(oo) // thus flatten(oo)
//   requires o in flatten(oo) // thus flatten(oo)
//   //requires objectInFlatten(k,o.owner)
//   requires inside(o,k)
//
//   //  requires v in co  //this is unimagineably WRONG
//   requires v == m.m[k]
//   requires c == m.m[o]
//
//   requires v in flatten(cb)
//   requires o in flatten(oo)
//    ensures c in flatten(co)
//
//    ensures flattenInFlatten(ob,oo)
//
// //   ensures v in c.AMFO
// //   ensures v in flatten(cb)
//   // ensures v in flatten(co)
//   // ensures c in flatten(co) //hmmm
//   // ensures flattenInFlatten(cb,co)
//   // ensures flatten(co) >= flatten(cb)
// {
//   assert AllReady(oo);
//   assert AllReady(ob);
//   assert AllReady(co);
//   assert AllReady(cb);
//
//   assert c == m.m[o];
// //  assert v in c.AMFO;
//
//   // assert k != o;
//   // assert k in o.AMFX;
//   assert inside(o,k);
//
// //   assert exists p <- o.owner :: inside(p,k);
// //   var p :| (p in o.owner) && inside(p,k);
//
//   assert exists p <- o.owner :: k in p.AMFO;
//   var p :| (p in o.owner) && k in p.AMFO;
//
//   assert inside(p,k) <==> (k in p.AMFO);
//
//   assert inside(p,k);
//
//   assert c == m.m[o];
//   assert p in o.owner;
//   assert o.Ready();
//   assert AllReady(oo);
//   assert o in flatten(oo);
//   OwnerInsideFlatten1(oo,o);
//   assert o.AMFO <= flatten(oo);
//   assert p in flatten(oo);
//   assert m.m.Keys >= flatten(oo);
//   assert p in m.m.Keys;
//
//   var d := m.m[p];
//
//   assert p in o.owner;
//   assert c == m.m[o];
//
//   if (p == m.o) {
//     assert (p != d);
//     assert (d == m.c);
//     assert (d.owner == m.clowner);
//     assert (d.bound == m.clbound);
//   } else if (outside(p,m.o)) {
//     assert p != m.o;
//     assert m.m[p] == d == p;
//     assert (d.bound == p.bound);
//     assert (d.owner == p.owner);
//   } else {
//       assert not(outside(p, m.o));
//       assert not(not(inside(p,m.o)));
//       assert inside(p,m.o);
//
//       assert not(p == m.o);
//       STRICTLY_COME_INSIDE(p,m.o);
//       assert strictlyInside(p, m.o);
//     assert (p != d);
//     assert (d.bound == mapThruKlon(p.bound, m));
//     assert (d.owner == mapThruKlon(p.owner, m));
//   } //end p==mo, m.promot  m.p
//
//   //  assert c.owner == mapThruKlon(o.owner,m);
//   //  assert d in c.owner;
//
//   if (p == k) { //weesa done?
//     assert c == m.m[o];
//     assert v == m.m[k];
//
//     assert inside(p,k);
//     assert v in flatten(cb);
//     assert c in flatten(co);
//     return;
//   }
//
//   assert k != p;
//   assert k in o.AMFX;
// //  assert objectInFlatten(k,p.owner);
// //  assert d in flatten(co);
// //  assert v in d.AMFO;
//   assert inside(p,k);
// //assert objectInFlatten(k,p.owner);
//   BENMORE(k,v,p,d,oo,ob,co,cb,m);
// }
//
//
//
//
//
//
// lemma OwnerInsideFlatten0(soup : OWNR, o : Object)
//   requires isFlat(soup)
//   requires o in (soup)
//   ensures o.AMFO <= (soup)
// {}
//
// lemma OwnerInsideFlatten1(soup : OWNR, o : Object)
//   requires AllReady(soup)
//   requires o.Ready()
//   requires o in flatten(soup)
//   ensures o.AMFO <= flatten(soup)
// {
//   assert isFlat(flatten(soup));
// }
//
//
// lemma {:timeLimit 30} NotGivenLightly(part : Object, soup : Owner)
//   //at least one of part's direct owners is on the way to whole.
//   requires part.Ready()
//   requires forall s <- soup :: s.Ready()
//   requires objectInFlatten(part,soup)
//   ensures (part in soup) || (exists s : Object <- soup :: objectInFlatten(part,s.owner))
// {
//   if (part in soup) { return; }
//
//   assert (exists s : Object <- soup :: objectInFlatten(part,s.owner));
// }
//
//
//
// predicate REALLY_FUCKING_IS_THERE(oo : Owner, k : Object) : (rv : bool)
//   decreases flatten(oo)
//   requires AllReady(flatten(oo))
//   requires k.Ready()
//
//   //  requires k in flatten(oo)
//   ensures rv <==> objectInFlattenNaked(k,oo)
//   ensures rv <==> objectInFlatten(k,oo)
//   ensures rv <==> ( k in flatten(oo) )
// {
//   || (k in oo)
//   || (exists o <- oo :: REALLY_FUCKING_IS_THERE(o.owner,k))
// }
//
//
//
// lemma FUCKING_REALLY_IS_THERE(oo : Owner, k : Object)
//   decreases flatten(oo)
//   requires AllReady(flatten(oo))
//   requires k.Ready()
//
//   requires k in flatten(oo)
//   ensures objectInFlattenNaked(k,oo)
//   ensures objectInFlatten(k,oo)
//   ensures ( k in flatten(oo) )
// {
//   //  || (k in oo)
//   //  || (exists o <- oo :: REALLY_FUCKING_IS_THERE(o.owner,k))
// }
//
//
//
// lemma  {:verify false}  EXMORE(oo : Owner, k : Object, co : Owner, v : Object, m : Klon)
//   //given objectInFlatten(b,oo), ensure  objectInFlatten(c,co)
//   //we search upwards from oo & co to find b & c
//   //we have some concrete set of owners oo and k is in oo
//
//   //need to show c in co
//
//   decreases flatten(oo)
//   requires AllReady(flatten(oo))
//   requires k.Ready()
//   requires AllReady(flatten(co))
//   requires v.Ready()
//   requires klonCalid(m)
//   requires m.m.Keys >= oo
//   requires k in m.m.Keys
//
//   //requires co == mapThruKlon(oo, m)
//   //this only applies to inside & perhas outside
//   //but NOT if we're at an the pivot!
//   //so let's not do that then
//   requires v  == m.m[k]   //the question is not whether c is the clone of b
//   //or even whether m.m[b] exists to be found
//   //the question is solely whether the ownership relationship
//   //betweken co and c parallels that between oo and b
//
//   requires k in flatten(oo)
//   ensures objectInFlatten(k,oo)
//   ensures (flatten(oo) >= k.AMFO)
//
//   //ERR  ensures objectInFlatten(v,co)
//   //ERR  ensures v in flatten(co)
//   //ERR  ensures (flatten(co) >= v.AMFO)
//
// {
//   NotGivenLightly(k,oo);  //redundant but I'm not going to delete a call to "not given lightly
//   BUNKY(k,oo); ///?
//   assert klonLine(k,v,m);
//   assert klonIdentity(k,v,m);
//
//   //from klonIdentity
//   if (k == m.o) {
//
//     assert  && (v == m.m[k])
//             && (k != v)
//             && (v == m.c)
//             && (v.owner == m.clowner)
//             && (v.bound == m.clbound)
//       ;
//
//     assert v == m.m[k];
//     // assert co == mapThruKlon(oo,m);  //  not clear that these make sense
//     // assert v in co;                  //  cos well  assert co == v.owner;    // should **fail**
//
//     ////////////////////////
//     //  FUCKED ///  work out the shit shit shit what to do here     ///
//     ////////////////////////
//     assume objectInFlatten(v,co);
//     ////////////////////////
//     //  FUCKED ///  work out the shit shit shit what to do here     ///
//     ////////////////////////
//
//   } else if (outside(k, m.o))  { ///////////////////////////////////////////////////////////////////
//     assert k != m.o;
//     assert k == v;
//     assert k.bound == v.bound;
//     assert k.owner == v.owner;
//
//     assert flatten(k.owner) == flatten(v.owner);
//
//     assert objectInFlatten(k,oo);
//
//   } else { //////////////////////////////////////////////////////////////////////////////
//     assert strictlyInside(k, m.o) by {
//       assert not(outside(k, m.o));
//       assert not(not(inside(k,m.o)));
//       assert inside(k,m.o);
//
//       assert not(k == m.o);
//       STRICTLY_COME_INSIDE(k,m.o);
//       assert strictlyInside(k, m.o);
//     }
//     assert k != m.o;
//     assert k != v;
//     assert v.bound == mapThruKlon(k.bound, m);
//     assert v.owner == mapThruKlon(k.owner, m);
//
//
//     assert objectInFlatten(k,oo);
//
//   } ////////////////////////////////////////////////////////////////////////////////////
//
//   //////
//   ////////
//   ////////////
//   ///////////////// MOVIN' ON UP
//
//   assert objectInFlatten(k,oo);
//   //ERR   assert objectInFlatten(v,co);
// }
//
//
//
// //{:timeLimit 30}
// lemma {:verify false}  AVIEMORE(oo : Owner, k : Object, co : Owner, v : Object, m : Klon)
//   //given objectInFlatten(b,oo), ensure  objectInFlatten(c,co)
//   //we search upwards from oo & co to find b & c
//   decreases flatten(oo)
//   requires AllReady(flatten(oo))
//   requires k.Ready()
//   requires AllReady(flatten(co))
//   requires v.Ready()
//   requires klonCalid(m)
//   requires m.m.Keys >= oo
//   requires k in m.m.Keys
//
//   //requires co == mapThruKlon(oo, m)
//   //this only applies to inside & perhas outside
//   //but NOT if we're at an the pivot!
//   //so let's not do that then
//   requires v  == m.m[k]   //the question is not whether c is the clone of b
//   //or even whether m.m[b] exists to be found
//   //the question is solely whether the ownership relationship
//   //betweken co and c parallels that between oo and b
//
//   requires k in flatten(oo)
//
//   //////////////////////////////////////////////
//   requires k in oo
//   //////////////////////////////////////////////
//
//   ensures objectInFlatten(k,oo)
//   ensures (flatten(oo) >= k.AMFO)
//
//   //  ensures objectInFlatten(v,co)
//   //  ensures v in flatten(co)
//   //  ensures (flatten(co) >= v.AMFO)
//
// {
//   assert objectInFlatten(k,oo);
//   assert (flatten(oo) >= k.AMFO);
//
//   if (k == m.o) {
//
//     assume objectInFlatten(v,co);
//
//   } else if (outside(k, m.o)) {
//     assert m.m[k] == k == v;
//     assert k == v;
//     assert k.owner == v.owner;
//     assert k in oo;
//     //ERR      assert v in co;
//     //ERR      assert oo >= k.owner;
//     //ERR      assert v.owner == mapThruKlon(k.owner, m);
//     //ERR      assert co >= v.owner;
//     //ERR      assert objectInFlatten(v,co);
//
//   } else {
//     //ERR    assert strictlyInside(k, m.o);   //MAKES NOFUCKING SENSE!
//     assert k != m.o;
//     assert (k != v);
//     assert (v.bound == mapThruKlon(k.bound, m));
//     assert (v.owner == mapThruKlon(k.owner, m));
//     //ERR     assert co == mapThruKlon(oo, m);
//     //ERR     assert objectInFlatten(v,co);
//   }
//
//
//   //ERR    assert objectInFlatten(v,co);
//   //ERR    assert v in flatten(co);
//   //ERR    assert (flatten(co) >= v.AMFO);
// }
//
//
//
//
//
//
//
//
//
//
//
//
//
// function OWNER_OF_CLONE(k : Object, m : Klon) : (rv : Owner)
//   reads m.hns()
//   requires k.Ready()
//   requires klonCalid(m)
//   requires m.ownersInKlon(k)
//   requires m.objectInKlon(m.o)
//   ensures m.objectInKlon(k) ==> (rv == m.m[k].owner)
// {
//   if (k == m.o) then (m.clowner)
//   else if (outside(k, m.o))
//   then (assert k != m.o;
//         //assert k == m.m[k];
//         k.owner)
//   else (
//       assert strictlyInside(k, m.o);
//       mapThruKlon(k.owner, m))
// }
//
//
//
// lemma POINTWISE(aa : Owner, bb : Owner)
//   requires forall o <- aa :: o.Ready()
//   requires forall o <- bb :: o.Ready()
//   ensures (aa >= bb) <==> (forall o <- bb :: o in aa)
// {}
//
// lemma FLATWISE(aa : Owner, bb : Owner)
//   requires forall o <- aa :: o.Ready()
//   requires forall b <- bb :: b.Ready()
//   ensures (flatten(aa) >= flatten(bb))
//      <==> (forall b <- flatten(bb) :: b in flatten(aa))
//
//   ensures (flatten(aa) >= flatten(bb))
//      <==> (forall b <- flatten(bb) :: exists a <- aa :: b in a.AMFO)
//
//   ensures (flatten(aa) >= flatten(bb))
//      <==> (forall b <- bb :: exists a <- aa :: a.AMFO >= b.AMFO)
//
//   ensures (flatten(aa) >= flatten(bb))
//      <==> (forall b <- bb :: exists a <- aa :: inside(a,b))
//
//   ensures (flatten(aa) >= flatten(bb))
//      <==> (forall b <- bb :: flatten(aa) >= b.AMFO)
// {}
//
//
//
//
//
// predicate flattenInFlatten(bb : Owner, aa : Owner) : (rv : bool)
//   ensures rv <==> (flatten(aa) >= flatten(bb))
// {
//   assume forall b <- bb :: b.Ready();
//   assume forall a <- aa :: a.Ready();
//
//   forall b <- bb :: objectInFlatten(b, aa)
// }
//
// predicate objectIsATransitiveOwnerOf(b : Object, aa : Owner) : (rv : bool)
// { objectInFlatten(b, aa) }
//
// predicate objectInFlatten(b : Object, aa : Owner) : (rv : bool)
//   decreases flatten(aa)
//   ensures rv <==> b in flatten(aa)
// {
//   assume                   b.Ready();
//   assume forall a <- aa :: a.Ready();
//
//   || (b in aa)
//   || (exists a <- aa :: objectInFlatten(b,a.owner))
// }
//
// predicate objectInFlattenNaked(b : Object, aa : Owner) : (rv : bool)
//   decreases flatten(aa)
// {
//   assume                   b.Ready();
//   assume forall a <- aa :: a.Ready();
//
//   || (b in aa)
//   || (exists a <- aa :: objectInFlatten(b,a.owner))
// }
//
// lemma FUNKY(b : Object, a : Object)
//   requires b.Ready()
//   requires a.Ready()
//   requires b in a.AMFO
//   ensures a.AMFO >= b.AMFO
//   ensures inside(a,b)
// {}
//
// lemma JUNKY(b : Object, aa : Owner)
//   requires b.Ready()
//   requires forall o <- aa :: o.Ready()
//   ensures objectInFlatten(b,aa) <==> exists a <- aa :: inside(a,b)
//   ensures objectInFlatten(b,aa) <==> exists a <- aa :: (a.AMFO >= b.AMFO)
//   ensures objectInFlatten(b,aa) <==> (flatten(aa) >= b.AMFO)
//   ensures objectInFlatten(b,aa) <==> (b in flatten(aa))
//
//   ensures objectInFlatten(b,aa) <==> flattenInFlatten({b},aa)
// {}
//
//
// lemma MUNKY(b : Object, aa : Owner, cc : Owner)
//   requires b.Ready()
//   requires forall o <- aa :: o.Ready()
//   requires forall o <- cc :: o.Ready()
//   requires flatten(aa) >= flatten(cc)
//   requires objectInFlatten(b,cc)
//   ensures objectInFlatten(b,aa)
// {}
//
// lemma BUNKY(b : Object, aa : Owner)
//   requires b.Ready()
//   requires forall o <- aa :: o.Ready()
//    ensures (flatten(aa) >= b.AMFO) <==> (b in flatten(aa))
//    ensures objectInFlatten(b,aa) <==> (b in flatten(aa))
// {}
//
// lemma DUNKY(b : Object)
//   requires b.Ready()
//   ensures flatten(b.owner) == b.AMFX
// {}
//
// lemma ZUNKY(o : Object, m : Klon)
//  requires klonCalid(m)
//  requires m.objectInKlon(o)
//   ensures m.allInKlon(o.AMFO)
//   {}
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
//
// // lemma SUPA_KLON(os : Owner, m : Klon)
// //   requires AllReady(os)
// //   requires klonCalid(m)
// //   requires m.m.Keys >= os
// //    ensures forall x <- os, y <- os
// //                     | strictlyInside(x,m.o) && strictlyInside(y,m.o) && colinear(x.AMFO,y.AMFO)
// //                     :: inside(x,y) <==> inside(m.m[x], m.m[y])
// //     {}
//
// // predicate ownerReaching(seed : Object, pivot : Object, owner : Object) : (rv : bool)
// //   requires seed.Ready() && pivot.Ready() && owner.Ready()  requires inside(seed, owner)  reads {  }
// //     {inside(owner,pivot) || outside(seed,pivot)}
//
// //
// // lemma collectOwnerReaching_MONOTONIC(soup0 : OWNR, soup1 : OWNR, pivot : Object)
// //   requires AllReady(flatten(soup0)) && AllReady(flatten(soup1)) && pivot.Ready()
// //   requires flatten(soup0) >= flatten(soup1)
// //
// //    ensures collectOwnerReaching(soup0,pivot)  >= collectOwnerReaching(soup1,pivot)
// // {
// //   var rv0 := collectOwnerReaching(soup0,pivot);
// //   var rv1 := collectOwnerReaching(soup1,pivot);
// //   assert rv0 == (set o <- soup0, owner <- o.AMFO | PART_INSIDE_OWNER(soup0,pivot); ownerReaching(o,pivot,owner) :: owner);
// //   assert rv1 == (set o <- soup1, owner <- o.AMFO | PART_INSIDE_OWNER(soup1,pivot); ownerReaching(o,pivot,owner) :: owner);
// //   assert rv0 >= rv1;
// //   assert collectOwnerReaching(soup0,pivot)     >= collectOwnerReaching(soup1,pivot);
// // }



































lemma CLONING_PRESERVES_INSIDE(k : Object, v : Object, l : Object, w : Object, m : Klon)
  requires k.Ready()
  requires v.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(k)
  requires v == m.m[k]
  requires klonLine(k,v,m)

  requires l.Ready()
  requires w.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(l)
  requires w == m.m[l]
  requires klonLine(l,w,m)



  ensures inside(k,l) <==> inside(v,w)
  ensures strictlyInside(k,l) <==> strictlyInside(v,w)
  { }


lemma CLONING_PRESERVES_OWNERSHIP0(oo : Owner, ob : Owner, co : Owner, cb : Owner, m : Klon)
  //given recOwnerReaching(oo,ob,m.o), ensure recOwnerReaching(co,cb,m.c)

  requires AllReady(flatten(oo))
  requires AllReady(flatten(ob))
  requires AllReady(flatten(co))
  requires AllReady(flatten(cb))
  requires klonCalid(m)
  requires m.m.Keys >= flatten(oo)
  requires m.m.Keys >= flatten(ob)
  requires m.m.Values >= flatten(cb)

  //requires recOwnerReaching(oo,ob,m.o)
requires flatten(oo) >= flatten(ob)
//    requires moreElementsReaching(oo,ob,m.o)
//    requires supersetReaching(oo,ob,m.o)

//requires moreFlattenThanMandelsong(oo,ob,m.o)

  requires co == mapThruKlon(oo,m)
  requires cb == mapThruKlon(ob,m)

 // ensures recOwnerReaching(co,cb,m.c)
ensures flatten(co) >= flatten(cb)
//  requires forall b <- flatten(ob) :: exists a <- flatten(oo) :: inside(a,b)
//   ensures forall b <- flatten(cb) :: exists a <- flatten(co) :: inside(a,b)
// ensures moreFlattenThanMandelsong(co,cb,m.c)
{
  assert forall b <- collectOwnerReaching(ob,m.o) :: exists a <- oo :: inside(a,b);

  forall b <- collectOwnerReaching(ob,m.o)
    ensures (exists a <- oo :: inside(a,b) && inside(m.m[a],m.m[b]))
  {

    if (b == m.o)
      {
          //do something magic!
            assume  (exists a <- oo :: inside(a,b) && inside(m.m[a],m.m[b]));
      }
     else if (outside(b, m.o)) {
            assert b != m.o;
            assert b == m.m[b];
            assert  (exists a <- oo :: inside(a,b) && inside(m.m[a],m.m[b]));
     } else {
     assert strictlyInside(b,m.o);
           assert exists a <- oo :: inside(a,b);
           var a :| (a in oo) && inside(a,b);
           CLONING_PRESERVES_INSIDE(b,m.m[b],a,m.m[a],m);
           assert exists a <- co :: inside(a,m.m[b]);
     }
  }

  assert forall b <- collectOwnerReaching(cb,m.o) :: exists a <- co :: inside(a,b);
}









lemma CLONING_PRESERVES_OWNERSHIP3(oo : Owner, ob : Owner, co : Owner, cb : Owner, m : Klon)
  //given recOwnerReaching(oo,ob,m.o), ensure recOwnerReaching(co,cb,m.c)

  requires AllReady(flatten(oo))
  requires AllReady(flatten(ob))
  requires AllReady(flatten(co))
  requires AllReady(flatten(cb))
  requires klonCalid(m)
  requires m.m.Keys >= flatten(oo)
  requires m.m.Keys >= flatten(ob)
  requires m.m.Values >= flatten(cb)

  //requires recOwnerReaching(oo,ob,m.o)
  //requires flatten(oo) >= flatten(ob)
//    requires moreElementsReaching(oo,ob,m.o)
//    requires supersetReaching(oo,ob,m.o)

requires forall b <- flatten(ob) :: exists a <- oo :: inside(a,b)

  requires co == mapThruKlon(oo,m)
  requires cb == mapThruKlon(ob,m)

 // ensures recOwnerReaching(co,cb,m.c)
 //ensures flatten(co) >= flatten(cb)
//  requires forall b <- flatten(ob) :: exists a <- flatten(oo) :: inside(a,b)
//   ensures forall b <- flatten(cb) :: exists a <- flatten(co) :: inside(a,b)
ensures forall b <- flatten(cb) :: exists a <- co :: inside(a,b)
{
  assert forall b <- flatten(ob) :: exists a <- oo :: inside(a,b);

  forall b <- flatten(ob) {
 //    assert exists a <- oo :: inside(a,b);
  //   var a :| (a in oo) && inside(a,b);
  var a := m.m[b];
     CLONING_PRESERVES_INSIDE(b,a,m.m[b],m.m[a],m);
     assert exists a <- co :: inside(a,m.m[b]);
  }

  assert forall b <- flatten(cb) :: exists a <- co :: inside(a,b);
}




lemma GUTTER0(oo : Owner, ob : Owner, co : Owner, cb : Owner, m : Klon)
  requires AllReady(flatten(oo))
  requires AllReady(flatten(ob))
  requires AllReady(flatten(co))
  requires AllReady(flatten(cb))
  requires klonCalid(m)
  requires m.m.Keys >= flatten(oo)
  requires m.m.Keys >= flatten(ob)
  requires m.m.Values >= flatten(cb)

  requires (forall b <- flatten(ob) :: exists a <- oo :: inside(a,b))
   ensures (flatten(oo) >= flatten(ob))
 { }





lemma GUTTER1(oo : Owner, ob : Owner, co : Owner, cb : Owner, m : Klon)
  requires AllReady(flatten(oo))
  requires AllReady(flatten(ob))
  requires AllReady(flatten(co))
  requires AllReady(flatten(cb))
  requires klonCalid(m)
  requires m.m.Keys >= flatten(oo)
  requires m.m.Keys >= flatten(ob)
  requires m.m.Values >= flatten(cb)

  requires (flatten(oo) >= flatten(ob))
   ensures (forall b <- flatten(ob) :: exists a <- oo :: inside(a,b))
 {

  forall b <- flatten(ob) ensures (exists a <- oo :: inside(a,b))
    {
      assert b in flatten(ob);
      assert (flatten(oo) >= flatten(ob));
      assert b in flatten(oo);
      if (b in oo) { assert inside(b,b);  assert exists a <- oo ::  inside(a,b); }
    }

 }


 lemma GUTTER2(oo : Owner, ob : Owner, co : Owner, cb : Owner, m : Klon)
  requires AllReady(flatten(oo))
  requires AllReady(flatten(ob))
  requires AllReady(flatten(co))
  requires AllReady(flatten(cb))
  requires klonCalid(m)
  requires m.m.Keys >= flatten(oo)
  requires m.m.Keys >= flatten(ob)
  requires m.m.Values >= flatten(cb)

  ensures (forall b <- flatten(ob) :: exists a <- oo :: inside(a,b))
            <==>
           (flatten(oo) >= flatten(ob))
 {
   if ((forall b <- flatten(ob) :: exists a <- oo :: inside(a,b)))
      { GUTTER0(oo, ob, co, cb, m); return; }

   if (flatten(oo) >= flatten(ob))
      { GUTTER1(oo, ob, co, cb, m); return; }
 }

















lemma CLONING_PRESERVES_OWNERSHIPX(oo : Owner, ob : Owner, co : Owner, cb : Owner, m : Klon)
  //given recOwnerReaching(oo,ob,m.o), ensure recOwnerReaching(co,cb,m.c)

  requires AllReady(flatten(oo))
  requires AllReady(flatten(ob))
  requires AllReady(flatten(co))
  requires AllReady(flatten(cb))
  requires klonCalid(m)
  requires m.m.Keys >= flatten(oo)
  requires m.m.Keys >= flatten(ob)
  requires m.m.Values >= flatten(cb)

  //requires recOwnerReaching(oo,ob,m.o)
requires flatten(oo) >= flatten(ob)
//    requires moreElementsReaching(oo,ob,m.o)
//    requires supersetReaching(oo,ob,m.o)

//requires moreFlattenThanMandelsong(oo,ob,m.o)

  requires co == mapThruKlon(oo,m)
  requires cb == mapThruKlon(ob,m)


// ensures flatten(co) >= flatten(cb)

 // ensures recOwnerReaching(co,cb,m.c)
//  requires forall b <- flatten(ob) :: exists a <- flatten(oo) :: inside(a,b)
//   ensures forall b <- flatten(cb) :: exists a <- flatten(co) :: inside(a,b)
// ensures moreFlattenThanMandelsong(co,cb,m.c)
{
//  assert forall b <- collectOwnerReaching(ob,m.o) :: exists a <- oo :: inside(a,b);

  forall b <- collectOwnerReaching(ob,m.o)
  ensures (true)
  //   ensures (exists a <- oo :: inside(a,b) && inside(m.m[a],m.m[b]))
  {
//    assert klonLine(b,m.m[b],m);
    assert klonIdentity(b,m.m[b],m);

var k := b;  var v := m.m[k];

  assert (if (k == m.o) then (
                           && (k != v)
                           && (v == m.c)
                           && (v.owner == m.clowner)
                           && (v.bound == m.clbound)
      )
      else if (outside(k, m.o) ) then (
                          assert k != m.o;
                          k == v
     ) else (
          STRICTLY_COME_INSIDE(k, m.o);
          assert k != m.o;
          assert strictlyInside(k, m.o);
          && (k != v)
          && (v.bound == mapThruKlon(k.bound, m))
          && (v.owner == mapThruKlon(k.owner, m))
        ));


//     if (b == m.o)
//       {
// //        assert m.m[b] == m.c;
//           //do something magic!
// //assume  (exists a <- oo :: inside(a,b) && inside(m.m[a],m.m[b]));
//       }
//      else if (outside(b, m.o)) {
// //            assert b != m.o;
// //            assert b == m.m[b];
//      //KJX       assert  (exists a <- oo :: inside(a,b) && inside(m.m[a],m.m[b]));
//      } else {
//      assert strictlyInside(b,m.o);
//
//           //  assert exists a <- oo :: inside(a,b);
//           //  var a :| (a in oo) && inside(a,b);
//           //  CLONING_PRESERVES_INSIDE(b,m.m[b],a,m.m[a],m);
//           //  assert exists a <- co :: inside(a,m.m[b]);
//      }
  }

//KJX  assert forall b <- collectOwnerReaching(cb,m.o) :: exists a <- co :: inside(a,b);
}



lemma STUUUPID(k : Object, v : Object, m : Klon)
  requires k.Ready()
  requires v.Ready()
  requires klonCalid(m)
  requires klonIdentity(k,v,m)
  requires m.ownersInKlon(k)
  requires m.objectInKlon(m.o)
  {

  assert (if (k == m.o) then (
                           && (k != v)
                           && (v == m.c)
                           && (v.owner == m.clowner)
                           && (v.bound == m.clbound)
      )
      else if (outside(k, m.o) ) then (
                          assert k != m.o;
                          k == v
     ) else (
          assert k != m.o;
          STRICTLY_COME_INSIDE(k,m.o);
          assert strictlyInside(k, m.o);
          && (k != v)
          && (v.bound == mapThruKlon(k.bound, m))
          && (v.owner == mapThruKlon(k.owner, m))
        ));


  }